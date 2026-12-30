[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/BachelorsInMeasurementTheory/build.yml?label=Lean%204)](https://github.com/catskillsresearch/BachelorsInMeasurementTheory/actions/workflows/build.yml)
[![HAL.science hal-05776281v1](https://img.shields.io/badge/HAL.science-hal--05776281v1-0f766e.svg)](https://hal.science/hal-05776281) 

# Bachelors In Measurement Theory

The accompanying report, *Bachelors In Measurement Theory*, is by **Lars Warren Ericson** (independent researcher, d/b/a Catskills Research Company).

This repository reconstructs an undergraduate path through the CMU 21-xxx catalog, sequenced so that Dana Scott's 1964 measurement theorems (1.1--4.1) and their infinite Boolean algebra extension can be read for understanding. Each course contributes one capstone problem developed in mathematical English with an accompanying Lean 4 / Mathlib module. On infinite Boolean algebras, nontriviality, nonnegativity, and finite cancellation yield an *almost agreeing* finitely additive probability measure (Wakker 1981, Theorem 4 and Corollary), not an exact representation in general, as formalized by the finite-cofinite lexicographic counterexample in `Course21410/LexCounterexample.lean` (pointed out during the Hexagon review). Across the library, `Course21321` proves in Lean only the necessity direction of a separation form of Scott's Theorems 1.1 and 1.2, which differs from Scott's statements about realizability in finite symmetric sets; the sufficiency directions are not proved there, in Lean or in English. Scott's Theorem 1.3 characterizes realizability of a binary relation on a finite rational set by conditions (5) and (6) and is not formalized; the equivalence over `ℚ` between rational and natural-number weights proved in `Course21321/Theorem13.lean` is the clearing-fractions step in Scott's proof of Theorem 1.2. The four vectors in `Course21321/Kraft.lean` sum to zero but are not the difference vectors of the Kraft–Pratt–Seidenberg example. `Course21292/Scott11.lean` formalizes the weak-duality direction of a separation statement related to Theorem 1.1. `Course21410/Representation.lean` (`representation_on_B`) assumes a positive, preference-agreeing Stone-space functional and proves nonnegativity, vanishing at `⊥`, finite additivity, and weak monotonicity upon restriction to `B`; normalization at `⊤` is assumed.

The student of record for the problem set is Giovanni Fabbro. The capstone source is Dana S. Scott, *Measurement Structures and Linear Inequalities* (J. Math. Psychology 1 (1964), 233–247).

The pin is `leanprover/lean4:v4.36.0-rc2`.

## Report and archival files

| File | Role |
|---|---|
| `BachelorsInMeasurementTheory.md` | Report barrel. TOC links into `report/` (phase barrels link into `courses/`) |
| `report/` | Report sections linked from the barrel |
| `BachelorsInMeasurementTheory.pdf` | Built report PDF |
| `docs/CMU_TECH_REPORT.md` | Report-number, build, and release checklist |
| `courses/` | Per-course English solutions |
| `BachelorsInMeasurementTheory/` | Sorry-free Lean 4 formalizations |
| `BachelorsInMeasurementTheory.lean` | Root importer |
| `BachelorsInMeasurementTheoryComparator/` | Unified Palomar `Challenge.lean` / `Solution.lean` package |
| `comparator.json`, `formalization.yaml` | Root Palomar Comparator configuration and v0.4 metadata |

## Palomar package

The repository provides one unified Palomar challenge (`comparator.json`, `formalization.yaml`, `BachelorsInMeasurementTheoryComparator/{Challenge,Solution}.lean`) whose single compared theorem is the counterexample below, using only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`):

1. `Course21410.lex_counterexample_main` — the finite-cofinite Boolean algebra `FinCofinNat` is infinite and carries a total preorder satisfying nonnegativity, nontriviality, and finite cancellation, which admits an almost-agreeing finitely additive probability measure (`lexP`, illustrating Wakker 1981, Theorem 4 and Corollary) yet admits no exact finitely additive probability measure. The counterexample was pointed out during the Hexagon review.

The necessity-only separation lemmas for Scott's Theorems 1.1 and 1.2, the clearing-fractions equivalence, and the cancellation example in `Course21321/Kraft.lean` are part of the library but are not compared, because the first two are elementary implications and the example vectors are not those of Kraft–Pratt–Seidenberg (1959).

```bash
# run mechanical preflight locally (requires ../palomar-preflight at vendor/PALOMAR_PREFLIGHT_PIN)
bash scripts/palomar_preflight.sh --mechanical-only
```

## Syllabus

| Phase | Course | Title | Role toward Scott (1964) |
| :---: | :---: | :--- | :--- |
| 1 | [21-120](courses/21-120.md) | Differential and Integral Calculus | FTC and differentiation of the integral |
| 1 | [21-122](courses/21-122.md) | Integration and Approximation | Comparison, integration by parts, Taylor remainder |
| 1 | [21-127](courses/21-127.md) | Concepts of Mathematics | Equivalence relations, explicit bijections, induction |
| 1 | [21-241](courses/21-241.md) | Matrices and Linear Transformations | Bases, dual bases, and the vector-space language of Theorem 1.1 |
| 1 | [21-228](courses/21-228.md) | Discrete Mathematics | Permutations, multisets, and the counting behind Theorems 1.2 and 3.2 |
| 2 | [21-355](courses/21-355.md) | Principles of Real Analysis I | Completeness, limsup/liminf, and compactness from axioms |
| 2 | [21-373](courses/21-373.md) | Algebraic Structures | Atoms and characteristic functions of finite Boolean algebras |
| 2 | [21-321](courses/21-321.md) | Interactive Theorem Proving | Formal statements of Theorems 1.1 and 1.2, and their equivalence |
| 3 | [21-292](courses/21-292.md) | Operations Research I | Simplex and LP duality, deriving Kuhn--Tucker / Theorem 1.1 from the dual |
| 3 | [21-329](courses/21-329.md) | Set Theory | Zorn's lemma, ultrafilters, and cardinal arithmetic |
| 4 | [21-651](courses/21-651.md) | General Topology | Stone spaces, compactness via Tychonoff, Stone representation |
| 4 | [21-720](courses/21-720.md) | Measure and Integration | Riesz representation and the induced finitely additive measure on \(B\) |
| 5 | [21-640](courses/21-640.md) | Introduction to Functional Analysis | Hahn--Banach extension, the step Scott cites and leaves unproved |
| 6 | [21-410 / 21-599](courses/21-410-21-599.md) | Independent Study | Full reconstruction of the infinite-algebra extension of Theorem 4.1 |
| 6 | [21-322](courses/21-322.md) | Topics in Formal Mathematics | Proof that the finite atomic picture is what the infinite machinery reduces to |

The conceptual buildup of that sequence is Figure 1. The Mathlib subsections required to read each course's Lean are Figure 2. The Lean library does not import across courses.

<!-- figure-caption: Conceptual buildup of the reconstructed 21-xxx syllabus toward Scott (1964). Blue nodes are courses, grouped by phase. Course nodes are hyperlinked to the corresponding course notes. -->
```mermaid
%%{init: {"flowchart": {"htmlLabels": true, "nodeSpacing": 24, "rankSpacing": 40}}}%%
flowchart TB
  classDef course fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a,stroke-width:1.2px

  subgraph P1["Phase 1"]
    C120["21-120<br/>Differential and Integral Calculus"]:::course
    C122["21-122<br/>Integration and Approximation"]:::course
    C127["21-127<br/>Concepts of Mathematics"]:::course
    C241["21-241<br/>Matrices and Linear Transformations"]:::course
    C228["21-228<br/>Discrete Mathematics"]:::course
  end

  subgraph P2["Phase 2"]
    C355["21-355<br/>Real Analysis"]:::course
    C373["21-373<br/>Algebraic Structures"]:::course
    C321["21-321<br/>Interactive Theorem Proving"]:::course
  end

  subgraph P3["Phase 3"]
    C292["21-292<br/>Operations Research"]:::course
    C329["21-329<br/>Set Theory"]:::course
  end

  subgraph P4["Phase 4"]
    C651["21-651<br/>General Topology"]:::course
    C720["21-720<br/>Measure and Integration"]:::course
  end

  subgraph P5["Phase 5"]
    C640["21-640<br/>Functional Analysis"]:::course
  end

  subgraph P6["Phase 6"]
    C410["21-410 / 21-599<br/>Independent Study"]:::course
    C322["21-322<br/>Formal Mathematics"]:::course
  end

  C241 --> C292
  C241 --> C321
  C228 --> C321
  C127 --> C321
  C292 --> C321
  C120 --> C122
  C122 --> C355
  C355 --> C720
  C373 --> C651
  C329 --> C651
  C651 --> C720
  C241 --> C640
  C355 --> C640
  C329 --> C410
  C651 --> C410
  C720 --> C410
  C640 --> C410
  C373 --> C322
  C321 --> C322
  C410 --> C322

  click C120 "courses/21-120.md" "21-120"
  click C122 "courses/21-122.md" "21-122"
  click C127 "courses/21-127.md" "21-127"
  click C241 "courses/21-241.md" "21-241"
  click C228 "courses/21-228.md" "21-228"
  click C355 "courses/21-355.md" "21-355"
  click C373 "courses/21-373.md" "21-373"
  click C321 "courses/21-321.md" "21-321"
  click C292 "courses/21-292.md" "21-292"
  click C329 "courses/21-329.md" "21-329"
  click C651 "courses/21-651.md" "21-651"
  click C720 "courses/21-720.md" "21-720"
  click C640 "courses/21-640.md" "21-640"
  click C410 "courses/21-410-21-599.md" "21-410 / 21-599"
  click C322 "courses/21-322.md" "21-322"
```

<!-- figure-caption: Mathlib subsections required to read each course. Orange nodes are Mathlib; blue nodes are courses. Course nodes are hyperlinked to the corresponding course notes. -->
```mermaid
%%{init: {"flowchart": {"htmlLabels": true, "nodeSpacing": 18, "rankSpacing": 50}}}%%
flowchart LR
  classDef course fill:#dbeafe,stroke:#1d4ed8,color:#1e3a8a,stroke-width:1.2px
  classDef mathlib fill:#fff7ed,stroke:#c2410c,color:#7c2d12,stroke-width:1.2px

  subgraph ML["Mathlib subsections"]
    direction TB
    style ML fill:#fff7ed,stroke:#c2410c,stroke-width:2px
    mlCalc["Analysis.Calculus"]:::mathlib
    mlInt["MeasureTheory.Integral"]:::mathlib
    mlTrig["Analysis.SpecialFunctions"]:::mathlib
    mlLimsup["Order.LiminfLimsup"]:::mathlib
    mlIPS["Analysis.InnerProductSpace"]:::mathlib
    mlNS["Analysis.NormedSpace"]:::mathlib
    mlMeas["MeasureTheory"]:::mathlib
    mlCpct["Topology.Compactness"]:::mathlib
    mlCMap["Topology.ContinuousMap"]:::mathlib
    mlLin["LinearAlgebra"]:::mathlib
    mlLMap["Algebra.Module.LinearMap"]:::mathlib
    mlRing["Algebra.Order.Ring"]:::mathlib
    mlBig["Algebra.BigOperators"]:::mathlib
    mlBA["Order.BooleanAlgebra"]:::mathlib
    mlZorn["Order.Zorn"]:::mathlib
    mlFilt["Order.Filter"]:::mathlib
    mlRat["Data.Rat / Quotient"]:::mathlib
    mlWF["Order.WellFounded"]:::mathlib
    mlPerm["Data.Fintype.Perm"]:::mathlib
    mlCard["SetTheory.Cardinal"]:::mathlib
  end

  subgraph CR["Courses"]
    direction TB
    style CR fill:#eff6ff,stroke:#1d4ed8,stroke-width:2px
    C120["21-120<br/>Differential and Integral Calculus"]:::course
    C122["21-122<br/>Integration and Approximation"]:::course
    C127["21-127<br/>Concepts of Mathematics"]:::course
    C241["21-241<br/>Matrices and Linear Transformations"]:::course
    C228["21-228<br/>Discrete Mathematics"]:::course
    C355["21-355<br/>Principles of Real Analysis I"]:::course
    C373["21-373<br/>Algebraic Structures"]:::course
    C321["21-321<br/>Interactive Theorem Proving"]:::course
    C292["21-292<br/>Operations Research I"]:::course
    C329["21-329<br/>Set Theory"]:::course
    C651["21-651<br/>General Topology"]:::course
    C720["21-720<br/>Measure and Integration"]:::course
    C640["21-640<br/>Introduction to Functional Analysis"]:::course
    C410["21-410 / 21-599<br/>Independent Study"]:::course
    C322["21-322<br/>Topics in Formal Mathematics"]:::course
  end

  mlCalc --> C120
  mlCalc --> C122
  mlInt --> C120
  mlInt --> C122
  mlTrig --> C120
  mlTrig --> C122
  mlRat --> C127
  mlWF --> C127
  mlLin --> C241
  mlIPS --> C241
  mlLMap --> C241
  mlPerm --> C228
  mlBig --> C228
  mlLimsup --> C355
  mlCpct --> C355
  mlBA --> C373
  mlBig --> C373
  mlLMap --> C321
  mlRing --> C321
  mlBig --> C321
  mlRing --> C292
  mlLin --> C292
  mlZorn --> C329
  mlFilt --> C329
  mlCard --> C329
  mlBA --> C651
  mlCMap --> C651
  mlCpct --> C651
  mlCMap --> C720
  mlBA --> C720
  mlMeas --> C720
  mlNS --> C640
  mlLMap --> C640
  mlBA --> C410
  mlBig --> C410
  mlMeas --> C410
  mlBA --> C322
  mlCMap --> C322
  mlMeas --> C322

  click C120 "courses/21-120.md" "21-120"
  click C122 "courses/21-122.md" "21-122"
  click C127 "courses/21-127.md" "21-127"
  click C241 "courses/21-241.md" "21-241"
  click C228 "courses/21-228.md" "21-228"
  click C355 "courses/21-355.md" "21-355"
  click C373 "courses/21-373.md" "21-373"
  click C321 "courses/21-321.md" "21-321"
  click C292 "courses/21-292.md" "21-292"
  click C329 "courses/21-329.md" "21-329"
  click C651 "courses/21-651.md" "21-651"
  click C720 "courses/21-720.md" "21-720"
  click C640 "courses/21-640.md" "21-640"
  click C410 "courses/21-410-21-599.md" "21-410 / 21-599"
  click C322 "courses/21-322.md" "21-322"
```

## Build

```bash
lake exe cache get
lake build
bash scripts/build_pdf.sh
```

`lake build` typechecks `BachelorsInMeasurementTheory`. The PDF script flattens the TOC-linked note tree from `BachelorsInMeasurementTheory.md`, writes `BachelorsInMeasurementTheory.tex`, and compiles the report PDF.

## Hexagon package

```bash
bash scripts/build_tex.sh
python3 scripts/build_hexagon.py
```

This writes the flat submission archive [`BachelorsInMeasurementTheory-hexagon.zip`](BachelorsInMeasurementTheory-hexagon.zip): pdfLaTeX + BibTeX, Lean listings inlined, figures beside the main `.tex`. `ScottMeasurement1964.pdf` is the 1964 source paper and is not included. `report/` holds the Markdown sections linked from the report barrel.
