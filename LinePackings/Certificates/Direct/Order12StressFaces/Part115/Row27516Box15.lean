module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.box27516_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.box27516_15_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.box27516_15_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.box27516_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.box27516_15_gram60

/-! # Gram checks for row 27516 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_15_gram20 : Tree 12 := .split 0 0x0 1 9 (93695463457501) box27516_15_gram21 box27516_15_gram34
private theorem box27516_15_gram20_checked : box27516_15_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27516_15_gram20_run box27516_15_gram20_left_eq box27516_15_gram20_right_eq box27516_15_gram21_checked box27516_15_gram34_checked

def box27516_15_gram19 : Tree 12 := .split 1 0x7194 5 9 (-67409182540458) box27516_15_gram20 box27516_15_gram51
private theorem box27516_15_gram19_checked : box27516_15_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27516_15_gram19_run box27516_15_gram19_left_eq box27516_15_gram19_right_eq box27516_15_gram20_checked box27516_15_gram51_checked

def box27516_15_gram18 : Tree 12 := .split 0 0x0 1 9 (129400946044848) box27516_15_gram19 box27516_15_gram60
private theorem box27516_15_gram18_checked : box27516_15_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram18_run box27516_15_gram18_left_eq box27516_15_gram18_right_eq box27516_15_gram19_checked box27516_15_gram60_checked

def box27516_15_gram0 : Tree 12 := .split 3 0x9184b2615061 5 9 (-104941993127314) box27516_15_gram1 box27516_15_gram18
private theorem box27516_15_gram0_checked : box27516_15_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_start = true :=
  Tree.checkToFrom_split_eq box27516_15_gram0_run box27516_15_gram0_left_eq box27516_15_gram0_right_eq box27516_15_gram1_checked box27516_15_gram18_checked

def box27516_15 : CoherenceTree 12 := .box box27516_15_gram0

theorem box27516_15_checked : box27516_15.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27516_15_gram0)
    box27516_15_start_eq box27516_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
