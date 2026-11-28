module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.box27773_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.box27773_3_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.box27773_3_gram22

/-! # Gram checks for row 27773 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_3_gram1 : Tree 12 := .split 0 0x0 1 2 (83458715433106) box27773_3_gram2 box27773_3_gram17
private theorem box27773_3_gram1_checked : box27773_3_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_3_gram1_run box27773_3_gram1_left_eq box27773_3_gram1_right_eq box27773_3_gram2_checked box27773_3_gram17_checked

def box27773_3_gram0 : Tree 12 := .split 4 0xa781923021303210 0 5 (113378073571005) box27773_3_gram1 box27773_3_gram22
private theorem box27773_3_gram0_checked : box27773_3_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_start = true :=
  Tree.checkToFrom_split_eq box27773_3_gram0_run box27773_3_gram0_left_eq box27773_3_gram0_right_eq box27773_3_gram1_checked box27773_3_gram22_checked

def box27773_3 : CoherenceTree 12 := .box box27773_3_gram0

theorem box27773_3_checked : box27773_3.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27773_3_gram0)
    box27773_3_start_eq box27773_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
