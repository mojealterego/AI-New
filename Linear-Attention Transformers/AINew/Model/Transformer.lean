import Mathlib
import AINew.Model.LinearAttention
import AINew.Model.Nonlinear

/-!
# One-layer linear-attention transformer

This module formalizes the one-layer architecture used by the paper:
token-only embedding (no positional encoding), attention heads, a residual
ReLU feed-forward network, and a linear unembedding.

Every head writes the current token into its memory before reading. The prior
token's residual vector is retained only for logits; the next feed operation
depends only on the memory and the newly supplied discrete token.
-/

namespace AINew.Model.Transformer

open AINew.Model.LinearAttention
open AINew.Model.Nonlinear

universe u

/-- The three attention variants studied by the paper. -/
inductive HeadMode where
  | vanilla
  | normalized
  | deltaRule
  deriving DecidableEq, Repr

/-- One scalar gate pair is part of every head; only delta-rule heads consume them. -/
structure AttentionHead (D K V : Type u) where
  queryWeights : Matrix K D
  keyWeights : Matrix K D
  valueWeights : Matrix V D
  outputWeights : Matrix D V
  mode : HeadMode
  decayGate : Gate D
  writeGate : Gate D

namespace AttentionHead

variable {D K V : Type u}

/-- Project the residual vector to a query. -/
def query [Fintype D] (head : AttentionHead D K V) (input : Vec D) : Vec K :=
  matrixVectorProduct head.queryWeights input

/-- Project the residual vector to a key. -/
def key [Fintype D] (head : AttentionHead D K V) (input : Vec D) : Vec K :=
  matrixVectorProduct head.keyWeights input

/-- Project the residual vector to a value. -/
def value [Fintype D] (head : AttentionHead D K V) (input : Vec D) : Vec V :=
  matrixVectorProduct head.valueWeights input

/-- Write the current token into the memory before computing its readout. -/
def write [Fintype D] [Fintype K] [DecidableEq K]
    (head : AttentionHead D K V) (memory : Memory K V) (input : Vec D) :
    Memory K V :=
  let currentKey := head.key input
  let currentValue := head.value input
  match head.mode with
  | .vanilla =>
      linearWrite memory currentKey currentValue
  | .normalized =>
      linearWrite memory currentKey currentValue
  | .deltaRule =>
      { state := deltaWrite (head.decayGate.eval input) (head.writeGate.eval input)
          memory.state currentKey currentValue
        keySum := memory.keySum }

/-- Read the updated memory using the current token's query. -/
def readout [Fintype D] [Fintype K]
    (head : AttentionHead D K V) (memory : Memory K V) (input : Vec D) : Vec V :=
  let currentQuery := head.query input
  match head.mode with
  | .vanilla => vanillaRead memory currentQuery
  | .normalized => normalizedRead memory currentQuery
  | .deltaRule => deltaRead memory.state currentQuery

/-- Project a head's readout back into the residual-stream dimension. -/
def projectedRead [Fintype D] [Fintype K] [Fintype V]
    (head : AttentionHead D K V) (memory : Memory K V) (input : Vec D) : Vec D :=
  matrixVectorProduct head.outputWeights (head.readout memory input)

end AttentionHead

/-- One-hidden-layer ReLU network W₂ ReLU(W₁x + b₁) + b₂. -/
structure FeedForward (D Hidden : Type u) where
  firstWeights : Matrix Hidden D
  firstBias : Vec Hidden
  secondWeights : Matrix D Hidden
  secondBias : Vec D

namespace FeedForward

variable {D Hidden : Type u}

/-- Hidden activations. -/
def hidden [Fintype D] (network : FeedForward D Hidden) (input : Vec D) : Vec Hidden :=
  fun index =>
    relu (matrixVectorProduct network.firstWeights input index + network.firstBias index)

/-- Feed-forward output before the residual addition. -/
def apply [Fintype D] [Fintype Hidden]
    (network : FeedForward D Hidden) (input : Vec D) : Vec D :=
  fun index =>
    matrixVectorProduct network.secondWeights (network.hidden input) index
      + network.secondBias index

end FeedForward

/-- A layer with a finite family of heads and one residual feed-forward network. -/
structure Layer (D H K V Hidden : Type u) where
  heads : H → AttentionHead D K V
  feedForward : FeedForward D Hidden

/-- One memory per head. -/
abbrev LayerMemory (H K V : Type u) := H → Memory K V

namespace Layer

variable {D H K V Hidden : Type u}

/--
One token through a layer. All heads first write to their own memory; only then
do all heads read. The summed head outputs and the feed-forward output both
use residual connections.
-/
def forward [Fintype D] [Fintype H] [Fintype K] [DecidableEq K]
    [Fintype V] [Fintype Hidden]
    (layer : Layer D H K V Hidden)
    (memory : LayerMemory H K V)
    (input : Vec D) :
    LayerMemory H K V × Vec D :=
  let updatedMemory : LayerMemory H K V :=
    fun headIndex => (layer.heads headIndex).write (memory headIndex) input
  let afterAttention : Vec D :=
    fun coordinate =>
      input coordinate +
        ∑ headIndex : H,
          (layer.heads headIndex).projectedRead
            (updatedMemory headIndex) input coordinate
  let output : Vec D :=
    fun coordinate =>
      afterAttention coordinate + layer.feedForward.apply afterAttention coordinate
  (updatedMemory, output)

end Layer

/-- A single-layer transformer with a token-only embedding and linear unembedding. -/
structure Transformer (Token D H K V Hidden : Type u) where
  embedding : Token → Vec D
  layer : Layer D H K V Hidden
  unembedding : Matrix Token D

namespace Transformer

variable {Token D H K V Hidden : Type u}

variable [Fintype D] [Fintype H] [Fintype K] [DecidableEq K]
  [Fintype V] [Fintype Hidden]

/-- Transformer attention memory: one memory cell per head. -/
abbrev MemoryState (_model : Transformer Token D H K V Hidden) :=
  LayerMemory H K V

/-- Recurrent state: attention memory plus the latest token's residual vector. -/
abbrev State (model : Transformer Token D H K V Hidden) :=
  model.MemoryState × Vec D

/-- Initial state: every head has empty memory and the residual vector is zero. -/
def initialState (model : Transformer Token D H K V Hidden) : model.State :=
  (fun _ => emptyMemory, fun _ => 0)

/-- Process one discrete token through the transformer's single layer. -/
def feed (model : Transformer Token D H K V Hidden)
    (state : model.State) (token : Token) : model.State :=
  model.layer.forward state.1 (model.embedding token)

/-- Next-token logits are the unembedding of the most recently computed residual vector. -/
def logits (model : Transformer Token D H K V Hidden)
    (state : model.State) : Vec Token :=
  matrixVectorProduct model.unembedding state.2

/--
The prior output/residual vector is not fed back into a new token's forward pass.
Only attention memory and the newly supplied token affect the new state.
-/
theorem feed_output_irrelevant
    (model : Transformer Token D H K V Hidden)
    (memory : model.MemoryState) (previous next : Vec D) (token : Token) :
    model.feed (memory, previous) token = model.feed (memory, next) token := rfl

/-- The latest residual vector affects logits through unembedding. -/
@[simp] theorem logits_second
    (model : Transformer Token D H K V Hidden)
    (memory : model.MemoryState) (residual : Vec D) :
    model.logits (memory, residual) = matrixVectorProduct model.unembedding residual := rfl

end Transformer

end AINew.Model.Transformer
