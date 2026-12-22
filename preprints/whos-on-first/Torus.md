# A second construction with 12,900 rulings

[AllOrders.py](AllOrders.py) checks this alternative to the smaller 10,710 construction in [Appendix B.7](whos-on-first.pdf#page=23). It trades more unresolved groups for an explicit initial assignment using the translation symmetry of a square grid. It also tests the examples about asking questions and correcting a false reply.

## A committee on the torus

Label the 1,024 names with the cells of a 32 by 32 grid. Rows and columns wrap around. For each bit $j$ from 1 through 10, take the union of rows 0 and $j$ and columns 0 and 1. Add $2(j-1)$ more cells, half from each column parity. Write $P$ for the committee and $r=|P|+1$ for the group size at this bit.

Use the signed bundles of Appendix B.7. For an outside name $i$ the bundle is just $P$ with $i$ added. Inside the committee, use the next two members $u,v$ in a fixed cyclic order and four fixed outsiders $x,y,z,w$. Give positive signs to the two groups that replace $u$ with $x,y$ and $v$ with $z,w$ respectively. Give a negative sign to the group replacing $i,u,v$ with all four outsiders. Each signed sum of incidence vectors is the same committee vector plus one at $i$. For all ten bits the number of terms is

$$\sum_{j=1}^{10}(1024+2(124+2(j-1)))=12900.$$

Reserve these groups, their complements and every grid translate of each. Two translated grids of lines share a line or have eight crossings. Deleting at most three cells on each side leaves an intersection. Distinct grids differ in at least 30 cells in each direction. Even the three deletions on one side and at most 22 extras on the other cannot close that gap. Coincident grids have the same bit by the shorter distance between rows. The sets then have equal size. This proves the small sets are incomparable and intersecting. It also proves incomparability after adding their complements.

Begin with the strict supersets of reserved groups winning. Translation symmetry gives uniform credit. Any reserved group can now be switched on independently.

## Giving everyone the right initial score

Assign the 1,024 different words to the 1,024 names. At each bit let $D$ be the 512 names assigned a one. Use all 512 translates of $P$ whose column shift is odd. By parity balance each name belongs to $|P|/2$ such translates.

Match the translates to $D$ so that a translate never contains its assigned name. Each translate has at least $512-|P|$ neighbors. Any larger family of translates has every name in $D$ as a neighbor, since each name is forbidden to only $|P|/2$ translates. Hall's condition holds. The program computes a matching.

For each matched translate, add the matched name and give the resulting group a permanent win. It is a translate of one of the outside bundles. The selected translates have distinct grids, all different from the unshifted one, since the row and column pairs have no periods. Summing the permanent incidence vectors cancels the committee bias and gives the centered contribution $(x_{ij}-1/2)/w_{r}$ for name $i$ with bit $x_{ij}$. The contributions decrease by factors exceeding two between successive bits. All initial shares are therefore distinct.

For each bit changing from zero to one turn on the signed bundle for the name, using the complement for a negative sign. Reverse the signs for a change from one to zero. Every assignment of all binary words has 512 ones per bit. The gains and losses therefore balance, the common committee terms cancel and each name receives its newly assigned score. Just one orientation of each term is ever needed. The finite-menu argument of the paper then applies.

The checks evaluate all 10,240 signed incidence identities, the 5,120 permanent wins and the resulting 1,024 scores. The proof gives all permutations without enumerating them.
