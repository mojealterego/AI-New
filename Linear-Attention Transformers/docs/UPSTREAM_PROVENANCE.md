# Provenance and reuse boundary

## Paper

Shaotong Sun, Linear-Attention Transformers Are Turing Complete: A Machine-Checked Proof in Lean 4, arXiv:2612.39772v1, submitted 22 December 2026.

- Abstract and metadata: https://arxiv.org/abs/2612.39772
- PDF: https://arxiv.org/pdf/2612.39772
- License shown by arXiv/PDF metadata: Creative Commons Attribution 4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/

AI-New attributes the paper as the source of the research result and mathematical architecture. When adapting or reproducing material from the paper, retain attribution, identify modifications, link the license, and do not imply endorsement.

## Reference formalization

The paper listing identifies the formalization repository:

- Repository: https://github.com/sauceeeeage/linearTransformer_turingCompleteness
- Referenced revision: 59270549521095d01fa71e21f858f9300bc19fa6
- Commit author and committer reported by GitHub: Shaotong Sun
- Commit subject: audit comparator against a Mathlib-only challenge; statement guide
- Project toolchain: Lean 4.33.0
- Mathlib tag: v4.33.0
- Mathlib commit resolved in the reference lake manifest: db584cd6d46c92f209a44c0f1c829460d327499d

The commit prefix 5927054 matches the revision named alongside the paper. This is strong provenance evidence that the public repository is the formalization associated with the paper.

## Separate source-code licensing boundary

A recursive listing of the reference GitHub repository's default branch did not contain a LICENSE file. The paper's CC BY 4.0 license does not by itself establish the license of every separate repository file. AI-New therefore treats the reference source repository as a technical source for inspection, not as permission to vendor or copy its Lean files.

AI-New's initial Lean modules are independently authored from the paper's mathematical definitions and architectural description. No Lean source file from the reference repository is copied into AI-New. Any future direct reuse of that repository's code requires a clear license or written permission from the copyright holder.

## Verification boundary

The GitHub repository metadata, reference commit metadata, file tree and pinned Mathlib revision were inspected. The reference source has not yet been cloned and built in this environment. No claim is made here that the reference project's build or audit scripts were rerun by AI-New.
