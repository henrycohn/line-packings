module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10.box13172_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10.box13172_10_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10.box13172_10_gram28

/-! # Gram checks for row 13172 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13172_10_gram1 : Tree 12 := .split 9 0xa57454baa57454baa57454baa57454baa574 3 10 (-122562726221777) box13172_10_gram2 box13172_10_gram13
private theorem box13172_10_gram1_checked : box13172_10_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_10_gram1_run box13172_10_gram1_left_eq box13172_10_gram1_right_eq box13172_10_gram2_checked box13172_10_gram13_checked

def box13172_10_gram0 : Tree 12 := .split 12 0x9286b086a27686b984b942a7a9b6b085b7a2a3726372a072 3 4 (110472211389600) box13172_10_gram1 box13172_10_gram28
private theorem box13172_10_gram0_checked : box13172_10_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_10_start = true :=
  Tree.checkToFrom_split_eq box13172_10_gram0_run box13172_10_gram0_left_eq box13172_10_gram0_right_eq box13172_10_gram1_checked box13172_10_gram28_checked

def box13172_10 : CoherenceTree 12 := .box box13172_10_gram0

theorem box13172_10_checked : box13172_10.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13172_10_gram0)
    box13172_10_start_eq box13172_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
