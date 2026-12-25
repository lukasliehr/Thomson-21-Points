# Part 4. From 63 contact graphs to 55 boxes

Part 3 leaves 63 rows, each with a contact graph and an interval for every product, in common labels. This part sharpens the intervals, shows that eight rows are impossible, and bounds the products at the crossings of 22 of the others. The result is the statement (I1) in Section 7. Part 6 uses nothing else from Parts 1 to 4.

The programs and certificates are in [Certificates/part4_boxes](../Certificates/part4_boxes). The leaf inequalities and trees are those of [Part 3](part3_contact_graphs.md), Sections 2 and 3.

| Step | Statement | Section |
|---|---|---|
| 4.1 | Lower bounds for 28 contacts | 2 |
| 4.2 | Bounds for the ten diagonals of five quadrilaterals | 3 |
| 4.3 | Bounds for the products at crossings and for eight contacts | 4 |
| 4.4 | The refined boxes of the 63 rows | 4 |
| 4.5 | Seven rows are impossible | 5 |
| 4.6 | The row 3/77 is impossible | 5 |
| 4.7 | At the crossings of 22 rows both products are below $.5$ | 6 |

**Setting.** $x$ is a global minimizer in common labels. $\mathcal C$ is the set of 54 common contacts and $\mathcal C_0=\mathcal C\setminus\lbrace\lbrace6,7\rbrace,\lbrace6,20\rbrace\rbrace$. The graph $\mathcal C_0$ has 52 edges and exactly eight automorphisms. The program [setting.py](../Certificates/part4_boxes/setting.py) computes them. Under these eight relabellings the pairs of $\mathcal C_0$ form nine orbits. The six variable diagonals together with $\lbrace6,7\rbrace$, $\lbrace6,20\rbrace$, $\lbrace10,17\rbrace$, $\lbrace8,17\rbrace$ form three more orbits. These ten pairs are the diagonals of five quadrilaterals of $\mathcal C_0$.

## 1. Pooled comparisons

Steps 4.1 to 4.3 prove statements of the following form for many rows: in the row $r$ the product $t_e$ is at least $v$, or is below $v$. The negation cuts the box of the row to a smaller one. It is carried from the common labels to the labels of the completion, and then by an automorphism of the completion to the smallest possible image of the pair $e$. All boxes of this kind with the same completion and the same image are enclosed in one box, by taking the smallest lower and the largest upper end points. A tree excludes this box. So one tree proves the statement for several rows and several pairs at once.

The symmetries only collect different statements in one computation. No symmetry of the minimizer is assumed.

## 2. Lower bounds for 28 contacts

| Pair | Pairs in its orbit | Lower bound |
|---|---:|---:|
| 3–11 | 4 | $.545$ |
| 6–17 | 4 | $.537$ |
| 6–8 | 8 | $.540$ |
| 0–1 | 4 | $.521$ |
| 0–4 | 8 | $.516$ |

For the rows of the completion 3 and the pairs with the image 97 the bound is $.501$ instead of $.516$. In twelve rows other common labels are possible as well: one or two permutations $p$ from the list `images.json` map the pairs of $\mathcal C_0$ to contacts again. The same bounds are proved for the pairs $p(e)$, except if the image of $p(e)$ in the completion 8 is 45 or 62. There only $.455$ and $.450$ are proved. For these statements it does not matter how the list was found. `contacts.xz` has 45 trees with 106 leaves.

## 3. Ten diagonals

The products of the pairs in the orbit of $\lbrace6,7\rbrace$ lie in $[0,.741)$, those in the orbit of $\lbrace0,2\rbrace$ in $[0,.730)$, and those in the orbit of $\lbrace8,17\rbrace$ in $[0,.728)$. This is proved on the boxes that already have the bounds of Section 2. `diagonals.xz` has 21 trees with 124 leaves.

## 4. Crossings, eight contacts, refined boxes

At a crossing the retained diagonal has a product below $.535$, $.540$ or $.550$ and the omitted one below $.490$ or $.495$. The number depends on the image of the pair in the completion. The eight contacts in the orbit of $\lbrace3,12\rbrace$ have products at least between $.470$ and $.515$, again depending on the image. Three of the possible images have no such bound. The tables are `RETAINED`, `OMITTED` and `EIGHT` in [bounds.py](../Certificates/part4_boxes/bounds.py). `crossings.xz` has 24 trees with 32 leaves, which start from the boxes of Part 3.

The *refined box* of a row is its box from Part 3 with all bounds of Sections 2 to 4, tightened with the rules of Part 3. The refined boxes are listed in [refined.json](../Certificates/part4_boxes/refined.json). **They contain the products of every global minimizer in this row, in every labelling that realizes the row.**

## 5. Eight impossible rows

**Seven rows.** [exclusions.py](../Certificates/part4_boxes/exclusions.py) reads one tree for each of the rows 3/40, 3/123, 3/155, 7/2, 7/17, 7/57 and 8/71. It excludes the refined box. The trees have 476, 456, 909, 794, 290, 232 and 601 leaves.

**The row 3/77.** It has 59 contacts and two crossings. The program is [row_3_77.py](../Certificates/part4_boxes/row_3_77.py), with 802 leaves. Let $R$ be the set of its 55 uncrossed contacts. The completion has exactly one automorphism $\sigma$ apart from the identity. In common labels it preserves the completion, the contacts and both crossings, and it exchanges the pairs $\lbrace0,2\rbrace$ and $\lbrace0,15\rbrace$ of $R$.

1. *Cover.* A tree excludes the refined box except for eleven small boxes $B_1,\dots,B_{11}$. On the way to an open box no cut of the kind `B` uses the symmetry: either the pair is fixed by $\sigma$, or the box is not mapped to itself. So every minimizer in this row lies in one of the eleven boxes with its given labels. In the excluded branches relabellings are allowed.
2. *Contacts.* On these boxes every pair of $R$ except the two mentioned has a product at least $.501$. For 46 of these 53 pairs the intervals show it. For each of the other seven consider the parts of the boxes with a product below $.501$. Either one tree excludes the smallest box that contains all of them, or there is one tree for each of them.
3. *Sum.* On these boxes $.950\le t_{0,2}+t_{0,15}\lt1.120$. The trees exclude $\psi\lt0$ for $\psi=1000(t_{0,2}+t_{0,15})-950$ and $\psi\le0$ for $\psi=1120-1000(t_{0,2}+t_{0,15})$, see Part 3, Section 2.5.
4. *Intersections.* The relabelled minimizer $x\circ\sigma$ lies in the same row, so it lies in one of the eleven boxes, too. So $x\in B_i\cap\sigma(B_k)$ for some $i,k$. Eleven of the 121 intersections are not empty. Up to the exchange of $x$ and $x\circ\sigma$ there are six: $(0,3)$, $(1,2)$, $(4,4)$, $(5,9)$, $(6,8)$, $(7,10)$, numbered from 0. In the case $(4,4)$ one may also assume $t_{0,2}\le t_{0,15}$. A tree excludes each of the six intersections. After every cut its boxes are tightened with the bounds for the sum, and with the order in the case $(4,4)$.

So 55 rows are left.

**Remark.** Five of these 55 rows, 3/4, 8/22, 8/23, 8/70 and 8/72, are impossible as well. This was proved in an earlier version of the argument. It is not needed, because the cells of Part 6 cover their refined boxes.

## 6. The products at a crossing

27 of the 55 rows have a crossing. For all of them except the five of the remark the following holds.

**Statement.** If two contacts of the row cross, the sum of their products is below $.940$. Both products are at least $.44$, so both are below $.5$.

The program is [crossing_sums.py](../Certificates/part4_boxes/crossing_sums.py). Let $p$ be the product of the retained and $q$ that of the omitted diagonal, $p\ge q$. For each of the 22 rows a tree excludes $p+q\ge h/1000$ in the refined box, where $h\le940$ is an integer. This is the case $\psi=h-1000(p+q)$ of Part 3, Section 2.5. The boxes are tightened with $p\ge h/2000$, $p\ge h/1000-q$ and $q\ge h/1000-p$. `sums.xz` has 1,022 leaves, all of the kinds L and H.

## 7. Result

**Theorem (I1).** *Every global minimizer has a labelling and one of the 55 rows of [rows.json](../Certificates/part6_cells/rows.json) such that*

1. *all 210 products lie in the closed intervals of the row,*
2. the 54 pairs of $\mathcal C$ are contacts, and among the other pairs exactly the variable diagonals marked in the word of the row are contacts,
3. in the 22 rows marked with `half` both products at the crossing are below $.5$.

*Proof.* A global minimizer has a completion by step 1.9. By Part 2 it is one of the 25, by Part 3 the minimizer belongs to one of the 63 rows in suitable labels, and by Section 5 to one of the 55. Its products lie in the refined box, and Section 6 gives the last statement. $\blacksquare$

The list rows.json is part of Part 6. The program [rows.py](../Certificates/part6_cells/rows.py) checks that it contains exactly the refined boxes of the 55 rows.
