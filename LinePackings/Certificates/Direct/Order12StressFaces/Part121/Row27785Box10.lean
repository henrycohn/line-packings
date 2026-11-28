module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.box27785_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.box27785_10_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.box27785_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.box27785_10_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.box27785_10_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.box27785_10_gram58

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_10_gram22 : Tree 12 := .split 2 0xb493b384 4 8 (-87426531517088) box27785_10_gram23 box27785_10_gram36
private theorem box27785_10_gram22_checked : box27785_10_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram22_run box27785_10_gram22_left_eq box27785_10_gram22_right_eq box27785_10_gram23_checked box27785_10_gram36_checked

def box27785_10_gram12 : Tree 12 := .split 0 0x0 3 4 (86887744548585) box27785_10_gram13 box27785_10_gram22
private theorem box27785_10_gram12_checked : box27785_10_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram12_run box27785_10_gram12_left_eq box27785_10_gram12_right_eq box27785_10_gram13_checked box27785_10_gram22_checked

def box27785_10_gram11 : Tree 12 := .split 0 0x0 4 8 (-66419593966142) box27785_10_gram12 box27785_10_gram57
private theorem box27785_10_gram11_checked : box27785_10_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram11_run box27785_10_gram11_left_eq box27785_10_gram11_right_eq box27785_10_gram12_checked box27785_10_gram57_checked

def box27785_10_gram10 : Tree 12 := .split 0 0x0 3 4 (125472224959788) box27785_10_gram11 box27785_10_gram58
private theorem box27785_10_gram10_checked : box27785_10_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram10_run box27785_10_gram10_left_eq box27785_10_gram10_right_eq box27785_10_gram11_checked box27785_10_gram58_checked

def box27785_10_gram0 : Tree 12 := .split 8 0x76b284303210b27676b2827143902130 4 8 (-108433469068034) box27785_10_gram1 box27785_10_gram10
private theorem box27785_10_gram0_checked : box27785_10_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_start = true :=
  Tree.checkToFrom_split_eq box27785_10_gram0_run box27785_10_gram0_left_eq box27785_10_gram0_right_eq box27785_10_gram1_checked box27785_10_gram10_checked

def box27785_10 : CoherenceTree 12 := .box box27785_10_gram0

theorem box27785_10_checked : box27785_10.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27785_10_gram0)
    box27785_10_start_eq box27785_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
