module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.box21891_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.box21891_12_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.box21891_12_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.box21891_12_gram50

/-! # Gram checks for row 21891 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_12_gram11 : Tree 12 := .split 0 0x0 1 2 (86088202525086) box21891_12_gram12 box21891_12_gram33
private theorem box21891_12_gram11_checked : box21891_12_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram11_run box21891_12_gram11_left_eq box21891_12_gram11_right_eq box21891_12_gram12_checked box21891_12_gram33_checked

def box21891_12_gram10 : Tree 12 := .split 0 0x0 2 4 (-66544478416456) box21891_12_gram11 box21891_12_gram50
private theorem box21891_12_gram10_checked : box21891_12_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram10_run box21891_12_gram10_left_eq box21891_12_gram10_right_eq box21891_12_gram11_checked box21891_12_gram50_checked

def box21891_12_gram0 : Tree 12 := .split 6 0x95a6b2a68531502121303210 2 4 (-106500795348453) box21891_12_gram1 box21891_12_gram10
private theorem box21891_12_gram0_checked : box21891_12_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_start = true :=
  Tree.checkToFrom_split_eq box21891_12_gram0_run box21891_12_gram0_left_eq box21891_12_gram0_right_eq box21891_12_gram1_checked box21891_12_gram10_checked

def box21891_12 : CoherenceTree 12 := .box box21891_12_gram0

theorem box21891_12_checked : box21891_12.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21891_12_gram0)
    box21891_12_start_eq box21891_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
