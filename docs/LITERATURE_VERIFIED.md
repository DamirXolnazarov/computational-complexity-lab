# Literature audit (Task 4): what was verified from primary text, and what was not
Date: 2026-12-25. Method: I extracted text from PDFs/HTML of the papers themselves (not search snippets) and quoted the
statements below. "Verified" means: the quoted statement was read in the paper's own text. It does NOT mean I read or
checked the proof. Where a copy is a preprint/manuscript or a scan, that is stated; journal volume/page data that did
not appear in the text I read are marked "not verified from the paper".

## VERIFIED (statement read in the paper)

### 1. Li & Yang, "3.1n − o(n) Circuit Lower Bounds for Explicit Functions" (ECCC TR21-023, version dated Feb 20, 2021)
Source read: Internet Archive copy of https://eccc.weizmann.ac.il/report/2021/023/download (43 pages). (The live ECCC site returned HTTP 200 with a "503 temporarily unavailable" page on 2026-12-25.)
**Theorem 1.1 (verbatim):** "Assume that C is a B2 circuit computing an affine disperser for sublinear dimension, then C has size at least 3.1n − o(n)."
Notes:
- The bound is for **affine dispersers**, which the paper's abstract says are "constructible in P". It is NOT a lower bound for an NP function. The abstract states: "it remains unknown whether there is an explicit function (for example, a function in NP) not computable by circuits of size 10n."
- Prior bounds quoted in the abstract: 3n − o(n) by Blum (TCS, 1984); (3 + 1/86)n − o(n) by Find et al. (FOCS 2016).
- STOC 2022 publication: stated on the authors' page, **not verified from the paper text I read** (preprint version).
- CORRECTION to earlier text: I wrote "best known explicit circuit lower bound ≈ 3.1n" without saying it concerns affine dispersers in P.

### 2. Williams, "Non-Uniform ACC Circuit Lower Bounds" (author's manuscript PDF, people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf, 31 pp.)
**Theorem 1.1 (verbatim):** "NTIME[2^n] does not have non-uniform ACC circuits of polynomial size."
**Theorem 1.2 (verbatim, abridged):** for every d and m there is a δ > 0 and a language in E^NP that fails to have non-uniform ACC circuits of depth d and size 2^{n^δ} with MOD_m gates.
**Theorem 1.3 (verbatim):** "There is a k > 0 such that, if satisfiability of C-circuits with n variables and n^c size can be solved in O(2^n / n^k) time for every c, then NTIME[2^n] doesn't have non-uniform polysize C-circuits."
Notes: the manuscript's own header carries a placeholder citation ("J. ACM 9, 4, Article 39 (March 2010)"); the published JACM details are not verified from this text. The Murray–Williams NQP ⊄ ACC⁰ claim in my earlier notes is **NOT verified** (not in this paper).

### 3. Aaronson & Wigderson, "Algebrization: A New Barrier in Complexity Theory" (author's PDF, scottaaronson.com/papers/alg.pdf, 50 pp.)
Abstract (verbatim, abridged): "Any proof of P ≠ NP will have to overcome two barriers: relativization and natural proofs. ... we present such a barrier [a third], which we call algebraic relativization or algebrization. ... we show that all known non-relativizing results based on arithmetization ... do indeed algebrize. Second, we show that almost all of the major open problems—including P versus NP, P versus RP, and NEXP versus P/poly—will require non-algebrizing techniques."
**Theorem 5.1 (verbatim):** "There exist A, Ã such that NP^Ã ⊆ P^A." **Theorem 5.3 (verbatim):** "There exist A, Ã such that NP^A ⊄ P^Ã." (Ã denotes the low-degree extension.) The table of contents states both "Proving P ≠ NP will require non-algebrizing techniques" and "Proving P = NP (or P = RP) will require non-algebrizing techniques".
Note: so the algebrization barrier applies to BOTH directions. Published TOCT 1(1) 2009: not verified from the text.

### 4. Baker, Gill, Solovay, "Relativizations of the P =? NP question", SIAM J. Comput. 4(4), December 1975
Source read: scanned original hosted at cse.ucdenver.edu (12 pp., OCR text; OCR drops math symbols, so statements are read through the OCR).
Printed header: "SIAM J. COMPUT. Vol. 4, No. 4, December 1975". Abstract (OCR, symbols lost): "we construct a recursive set A such that [P^A = NP^A]. On the other hand, we construct a recursive set B such that [P^B ≠ NP^B]." Theorem 1: there is an oracle A with P^A = NP^A (OCR text: "THEOREM 1. There is an oracle A such that A..."); Theorem 3 gives an oracle B (sparse) separating the classes.
Caveat: because OCR lost the symbols, the exact inclusion signs are inferred from the abstract wording and the paper's well-known content; the page range 431–442 is as quoted in secondary citations, not read in this scan.

### 5. Razborov & Rudich, "Natural Proofs" (author's manuscript PDF at Charles University, 26 pp., OCR-garbled with "/" artefacts)
Abstract (verbatim, slashes removed): "We show based on a hardness assumption that natural proofs can't prove super-polynomial lower bounds for general circuits. Without the hardness assumption, we are able to show that they can't prove exponential lower bounds (for general circuits) for the discrete logarithm problem."
**Theorem 4.1 (verbatim):** "There is no lower bound proof which is P/poly-natural against P/poly, unless H(G_k) ≤ 2^{k^{o(1)}} for every pseudo-random generator G_k: {0,1}^k → {0,1}^{2k} in P/poly. In particular, if 2^{n^ε}-hard functions exist then there is no P/poly-natural proof (against P/poly)."
Note: this is a CONDITIONAL barrier (depends on pseudorandom generators / hard functions existing). JCSS 55(1), 1997 pp. 24–35: from secondary citation records, not printed in the manuscript.

### 6. Bürgisser, Ikenmeyer, Panova, "No occurrence obstructions in geometric complexity theory" (arXiv:1604.06431v3)
Read: arXiv HTML v3 (read in part, not end-to-end). Abstract: "The permanent versus determinant conjecture is a major problem in complexity theory that is equivalent to the separation of the complexity classes VP_ws and VNP. ... We prove that this approach is impossible. However, we do not rule out the general approach ... via multiplicity obstructions as proposed by Mulmuley and Sohoni."
**Theorem 1.4 (verbatim):** "Let n,d,m be positive integers with n ≥ m^25 and λ ⊢ nd. If λ occurs in ℂ[Z_{n,m}], then λ also occurs in ℂ[Ω_n]. In particular, Conjecture 1.3 is false."
Notes: arXiv page says "To appear in the Journal of the AMS"; the 2019 JAMS date is not verified from what I read. FOCS 2016 preliminary version noted in the paper.

## NOT VERIFIED from primary text (do not cite as verified)
- **Haken (1985), "The intractability of resolution", Theoretical Computer Science 39, 297–308:** ScienceDirect returned 403; the DOI redirect gave a stub; no open copy found. Bibliographic data (volume, pages, DOI 10.1016/0304-3975(85)90144-6) come from bibliography/Crossref records, and the exponential lower bound for pigeonhole formulas from later papers' descriptions. **Our README/LOG statements about Haken are secondary.**
- **Mulmuley & Sohoni, "Geometric Complexity Theory I", SIAM J. Comput. 31(2) 2001, pp. 496–526:** no free copy found; only the citation string appearing in BIP's bibliography was seen.
- **"MS26 / 3.5n − o(n)" preprint:** appears only in a search snippet about an unrelated arXiv listing; **unverified, do not cite.**
- **Murray–Williams (NQP ⊄ ACC⁰); Cook–Reckhow (1979); proof-complexity surveys:** not read.
- Journal pagination for AW, RR, Williams, BIP: not verified from the texts read.

## What would resolve the rest
Haken and GCT I need institutional access or a copy supplied by someone with access (or the authors). Emailing authors was offered by the user; I did not send any email because free copies were found for most papers and the two remaining papers are not load-bearing for any claim the project makes beyond background citation.
