module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.box21109_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.box21109_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.box21109_6_gram14

/-! # Gram checks for row 21109 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_6_gram2 : Tree 12 := .split 0 0x0 1 2 (83508573173160) box21109_6_gram3 box21109_6_gram14
private theorem box21109_6_gram2_checked : box21109_6_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_6_gram2_run box21109_6_gram2_left_eq box21109_6_gram2_right_eq box21109_6_gram3_checked box21109_6_gram14_checked

def box21109_6_gram0 : Tree 12 := .split 38 0x804354815021213032107054845321535481502121303210b083845321535410b375b593543242315021213032102153805150212130321074857385847595a32153a0439043324021306310 0 7 (143233483144914) box21109_6_gram1 box21109_6_gram2
private theorem box21109_6_gram0_checked : box21109_6_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_start = true :=
  Tree.checkToFrom_split_eq box21109_6_gram0_run box21109_6_gram0_left_eq box21109_6_gram0_right_eq box21109_6_gram1_checked box21109_6_gram2_checked

def box21109_6 : CoherenceTree 12 := .box box21109_6_gram0

theorem box21109_6_checked : box21109_6.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21109_6_gram0)
    box21109_6_start_eq box21109_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
