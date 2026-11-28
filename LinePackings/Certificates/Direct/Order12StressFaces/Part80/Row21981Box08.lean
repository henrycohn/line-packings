module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08.box21981_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08.box21981_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08.box21981_8_gram6

/-! # Gram checks for row 21981 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21981_8_gram2 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 0 7 (172193475547876) box21981_8_gram3 box21981_8_gram6
private theorem box21981_8_gram2_checked : box21981_8_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_8_gram2_run box21981_8_gram2_left_eq box21981_8_gram2_right_eq box21981_8_gram3_checked box21981_8_gram6_checked

def box21981_8_gram0 : Tree 12 := .split 3 0x738594602130 0 7 (135426965260179) box21981_8_gram1 box21981_8_gram2
private theorem box21981_8_gram0_checked : box21981_8_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_8_start = true :=
  Tree.checkToFrom_split_eq box21981_8_gram0_run box21981_8_gram0_left_eq box21981_8_gram0_right_eq box21981_8_gram1_checked box21981_8_gram2_checked

def box21981_8 : CoherenceTree 12 := .box box21981_8_gram0

theorem box21981_8_checked : box21981_8.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21981_8_gram0)
    box21981_8_start_eq box21981_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
