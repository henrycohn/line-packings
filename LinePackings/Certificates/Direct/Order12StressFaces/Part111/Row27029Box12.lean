module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.box27029_12_gram92

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_12_gram19 : Tree 12 := .split 1 0xb051 3 11 (-61820651595398) box27029_12_gram20 box27029_12_gram43
private theorem box27029_12_gram19_checked : box27029_12_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram19_run box27029_12_gram19_left_eq box27029_12_gram19_right_eq box27029_12_gram20_checked box27029_12_gram43_checked

def box27029_12_gram11 : Tree 12 := .split 0 0x0 1 11 (83593960667366) box27029_12_gram12 box27029_12_gram19
private theorem box27029_12_gram11_checked : box27029_12_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram11_run box27029_12_gram11_left_eq box27029_12_gram11_right_eq box27029_12_gram12_checked box27029_12_gram19_checked

def box27029_12_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-97053141706337) box27029_12_gram2 box27029_12_gram11
private theorem box27029_12_gram1_checked : box27029_12_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram1_run box27029_12_gram1_left_eq box27029_12_gram1_right_eq box27029_12_gram2_checked box27029_12_gram11_checked

def box27029_12_gram65 : Tree 12 := .split 2 0xa17571b5 3 11 (-50841464320111) box27029_12_gram66 box27029_12_gram73
private theorem box27029_12_gram65_checked : box27029_12_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram65_run box27029_12_gram65_left_eq box27029_12_gram65_right_eq box27029_12_gram66_checked box27029_12_gram73_checked

def box27029_12_gram64 : Tree 12 := .split 0 0x0 1 11 (166925020174882) box27029_12_gram65 box27029_12_gram92
private theorem box27029_12_gram64_checked : box27029_12_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram64_run box27029_12_gram64_left_eq box27029_12_gram64_right_eq box27029_12_gram65_checked box27029_12_gram92_checked

def box27029_12_gram62 : Tree 12 := .split 4 0x61b5b781b351b051 3 11 (-75094767155764) box27029_12_gram63 box27029_12_gram64
private theorem box27029_12_gram62_checked : box27029_12_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram62_run box27029_12_gram62_left_eq box27029_12_gram62_right_eq box27029_12_gram63_checked box27029_12_gram64_checked

def box27029_12_gram0 : Tree 12 := .split 9 0x54103210a051502121505021a3b5b3528271 1 11 (125259490421124) box27029_12_gram1 box27029_12_gram62
private theorem box27029_12_gram0_checked : box27029_12_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_start = true :=
  Tree.checkToFrom_split_eq box27029_12_gram0_run box27029_12_gram0_left_eq box27029_12_gram0_right_eq box27029_12_gram1_checked box27029_12_gram62_checked

def box27029_12 : CoherenceTree 12 := .box box27029_12_gram0

theorem box27029_12_checked : box27029_12.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27029_12_gram0)
    box27029_12_start_eq box27029_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
