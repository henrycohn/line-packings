module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box07.box21981_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box07.box21981_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box07.box21981_7_gram6

/-! # Gram checks for row 21981 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21981_7_gram2 : Tree 12 := .split 0 0x0 0 7 (171578557018845) box21981_7_gram3 box21981_7_gram6
private theorem box21981_7_gram2_checked : box21981_7_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_7_gram2_run box21981_7_gram2_left_eq box21981_7_gram2_right_eq box21981_7_gram3_checked box21981_7_gram6_checked

def box21981_7_gram0 : Tree 12 := .split 23 0x21532130321021532130321021532130321021532130321021532130321021532130321073852153946021303210 0 7 (134566564109051) box21981_7_gram1 box21981_7_gram2
private theorem box21981_7_gram0_checked : box21981_7_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_7_start = true :=
  Tree.checkToFrom_split_eq box21981_7_gram0_run box21981_7_gram0_left_eq box21981_7_gram0_right_eq box21981_7_gram1_checked box21981_7_gram2_checked

def box21981_7 : CoherenceTree 12 := .box box21981_7_gram0

theorem box21981_7_checked : box21981_7.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21981_7_gram0)
    box21981_7_start_eq box21981_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
