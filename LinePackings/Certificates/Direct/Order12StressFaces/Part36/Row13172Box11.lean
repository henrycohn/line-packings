module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.box13172_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.box13172_11_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.box13172_11_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11.box13172_11_gram40

/-! # Gram checks for row 13172 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13172_11_gram15 : Tree 12 := .split 0 0x0 3 4 (67796111112115) box13172_11_gram16 box13172_11_gram21
private theorem box13172_11_gram15_checked : box13172_11_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_11_gram15_run box13172_11_gram15_left_eq box13172_11_gram15_right_eq box13172_11_gram16_checked box13172_11_gram21_checked

def box13172_11_gram1 : Tree 12 := .split 0 0x0 3 10 (-123895734610639) box13172_11_gram2 box13172_11_gram15
private theorem box13172_11_gram1_checked : box13172_11_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_11_gram1_run box13172_11_gram1_left_eq box13172_11_gram1_right_eq box13172_11_gram2_checked box13172_11_gram15_checked

def box13172_11_gram0 : Tree 12 := .split 11 0xb08686b984b942a7a9b6b085a574b7a2a3726372a072 3 4 (110096251819132) box13172_11_gram1 box13172_11_gram40
private theorem box13172_11_gram0_checked : box13172_11_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_11_start = true :=
  Tree.checkToFrom_split_eq box13172_11_gram0_run box13172_11_gram0_left_eq box13172_11_gram0_right_eq box13172_11_gram1_checked box13172_11_gram40_checked

def box13172_11 : CoherenceTree 12 := .box box13172_11_gram0

theorem box13172_11_checked : box13172_11.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13172_11_gram0)
    box13172_11_start_eq box13172_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
