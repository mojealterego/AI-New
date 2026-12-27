import AINew.Machine.CounterCompositionLoop

open AINew.Machine.Counter
open AINew.Machine.CounterComposition
open AINew.Machine.CounterCompositionLoop

def transferLoopFirstMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt

def transferLoopSecondMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt

def transferLoopStores (source target : Nat) : TransferStores Nat Nat where
  first := fun counter => if counter = 0 then source else 0
  second := fun counter => if counter = 0 then target else 0

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).first 0 = 0 := by
  apply transferStores_first_zero
  rfl

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).second 0 = 5 + n := by
  apply transferStores_second_add

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).first 1 = 0 := by
  apply transferStores_first_other
  decide

example (n : Nat) :
    (transferStores 0 0 n (transferLoopStores n 5)).second 1 = 0 := by
  apply transferStores_second_other
  decide

example (n : Nat) :
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      (2 * n)
      (linkedConfiguration (.first 0)
        (transferLoopStores n 5).first
        (transferLoopStores n 5).second
        7) =
    .fuelExhausted (linkedConfiguration (.first 0)
      (transferStores 0 0 n (transferLoopStores n 5)).first
      (transferStores 0 0 n (transferLoopStores n 5)).second
      7) :=
  runFuel_transfer_loop_one_short
    transferLoopFirstMachine transferLoopSecondMachine 0 0 0 n
    (transferLoopStores n 5) 7 rfl rfl

example (n : Nat) :
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      (2 * n + 1)
      (linkedConfiguration (.first 0)
        (transferLoopStores n 5).first
        (transferLoopStores n 5).second
        7) =
    .halted (linkedConfiguration (.second 0)
      (transferStores 0 0 n (transferLoopStores n 5)).first
      (transferStores 0 0 n (transferLoopStores n 5)).second
      7) := by
  simpa [transferLoopSecondMachine] using
    (runFuel_transfer_loop_status
      transferLoopFirstMachine transferLoopSecondMachine 0 0 0 n
      (transferLoopStores n 5) 7 rfl rfl)

example (n : Nat) :
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      (2 * n + 1)
      (linkedConfiguration (.first 0)
        (transferLoopStores n 5).first
        (transferLoopStores n 5).second
        7) =
    runFuel (composeMachine transferLoopFirstMachine transferLoopSecondMachine 0 0)
      0
      (linkedConfiguration (.second 0)
        (transferStores 0 0 n (transferLoopStores n 5)).first
        (transferStores 0 0 n (transferLoopStores n 5)).second
        7) := by
  apply runFuel_transfer_loop
  · rfl
  · rfl
