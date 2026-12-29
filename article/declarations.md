## Data availability

The certificates of all colourings are given in the appendices. The full colourings, the independent verifier, the program that checks the appendices again and the Lean formalisation are in the repository that contains this text (folders `colourings/`, `verification/` and `lean/`). The search programs are not part of the repository, and nothing in the proofs depends on them.

## Declaration of competing interest

The authors declare that they have no known competing financial interests or personal relationships that could have appeared to influence the work reported in this paper.

## Use of generative AI

This work was done by the authors together with Claude (Anthropic), used interactively through Claude Code. It started from an exact search program written by Michel Vasquez. The AI system wrote the search and verification programs, analysed their output, proposed the constructions and the statements, drafted the proofs and this text, and wrote the Lean formalisation, under the direction of the authors (Section [4.4](04-admissible-sequences.md#sec-method)).

The human authors have not checked the proofs written in this text line by line, and nobody outside the project has reviewed this text or the formalisation. The Lean statement of the main theorem is short and is meant to be read, but it has not yet been audited by a person either. Two things do not depend on this text: every colouring is verified cell by cell by an independent program, and the main theorem is checked by the Lean kernel.
