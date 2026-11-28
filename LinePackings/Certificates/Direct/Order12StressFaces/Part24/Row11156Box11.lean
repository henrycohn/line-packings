module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.box11156_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.box11156_11_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.box11156_11_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.box11156_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.box11156_11_gram56

/-! # Gram checks for row 11156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_11_gram20 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11156_11_gram21 box11156_11_gram50
private theorem box11156_11_gram20_checked : box11156_11_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram20_run box11156_11_gram20_left_eq box11156_11_gram20_right_eq box11156_11_gram21_checked box11156_11_gram50_checked

def box11156_11_gram2 : Tree 12 := .split 0 0x0 3 6 (69255196378392) box11156_11_gram3 box11156_11_gram20
private theorem box11156_11_gram2_checked : box11156_11_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram2_run box11156_11_gram2_left_eq box11156_11_gram2_right_eq box11156_11_gram3_checked box11156_11_gram20_checked

def box11156_11_gram1 : Tree 12 := .split 0 0x0 3 4 (104143206257738) box11156_11_gram2 box11156_11_gram55
private theorem box11156_11_gram1_checked : box11156_11_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram1_run box11156_11_gram1_left_eq box11156_11_gram1_right_eq box11156_11_gram2_checked box11156_11_gram55_checked

def box11156_11_gram0 : Tree 12 := .split 2 0xa0427261 3 6 (113014422351686) box11156_11_gram1 box11156_11_gram56
private theorem box11156_11_gram0_checked : box11156_11_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_start = true :=
  Tree.checkToFrom_split_eq box11156_11_gram0_run box11156_11_gram0_left_eq box11156_11_gram0_right_eq box11156_11_gram1_checked box11156_11_gram56_checked

def box11156_11 : CoherenceTree 12 := .box box11156_11_gram0

theorem box11156_11_checked : box11156_11.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11156_11_gram0)
    box11156_11_start_eq box11156_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
