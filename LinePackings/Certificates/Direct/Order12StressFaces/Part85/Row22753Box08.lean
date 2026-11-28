module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box08.box22753_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box08.box22753_8_gram6

/-! # Gram checks for row 22753 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22753_8_gram0 : Tree 12 := .split 19 0xb1a5b532a132a341321021303210a395a1428671537143714361735121602130641063103210 1 2 (89846567047177) box22753_8_gram1 box22753_8_gram6
private theorem box22753_8_gram0_checked : box22753_8_gram0.checkToFrom row22753Orientation.signs (fun _ => false) box22753_8_start = true :=
  Tree.checkToFrom_split_eq box22753_8_gram0_run box22753_8_gram0_left_eq box22753_8_gram0_right_eq box22753_8_gram1_checked box22753_8_gram6_checked

def box22753_8 : CoherenceTree 12 := .box box22753_8_gram0

theorem box22753_8_checked : box22753_8.withAngles row22753Pattern row22753Orientation.signs row22753Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22753Pattern) (s := row22753Orientation.signs) (cuts := row22753Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22753_8_gram0)
    box22753_8_start_eq box22753_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
