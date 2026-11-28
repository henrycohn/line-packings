module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.box23817_12_gram66

/-! # Gram checks for row 23817 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_12_gram12 : Tree 12 := .split 1 0x2160 0 7 (153981084390976) box23817_12_gram13 box23817_12_gram22
private theorem box23817_12_gram12_checked : box23817_12_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram12_run box23817_12_gram12_left_eq box23817_12_gram12_right_eq box23817_12_gram13_checked box23817_12_gram22_checked

def box23817_12_gram11 : Tree 12 := .split 0 0x0 1 2 (86989327729276) box23817_12_gram12 box23817_12_gram31
private theorem box23817_12_gram11_checked : box23817_12_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram11_run box23817_12_gram11_left_eq box23817_12_gram11_right_eq box23817_12_gram12_checked box23817_12_gram31_checked

def box23817_12_gram41 : Tree 12 := .split 6 0x216032106152605250212160 0 7 (190387394749418) box23817_12_gram42 box23817_12_gram51
private theorem box23817_12_gram41_checked : box23817_12_gram41.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram41_run box23817_12_gram41_left_eq box23817_12_gram41_right_eq box23817_12_gram42_checked box23817_12_gram51_checked

def box23817_12_gram58 : Tree 12 := .split 15 0x42614251a641916021303210615254612130321061522130321021303210 0 7 (190387394749418) box23817_12_gram59 box23817_12_gram66
private theorem box23817_12_gram58_checked : box23817_12_gram58.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram58_run box23817_12_gram58_left_eq box23817_12_gram58_right_eq box23817_12_gram59_checked box23817_12_gram66_checked

def box23817_12_gram40 : Tree 12 := .split 0 0x0 1 2 (86989327729276) box23817_12_gram41 box23817_12_gram58
private theorem box23817_12_gram40_checked : box23817_12_gram40.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram40_run box23817_12_gram40_left_eq box23817_12_gram40_right_eq box23817_12_gram41_checked box23817_12_gram58_checked

def box23817_12_gram10 : Tree 12 := .split 0 0x0 0 7 (172184239570197) box23817_12_gram11 box23817_12_gram40
private theorem box23817_12_gram10_checked : box23817_12_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram10_run box23817_12_gram10_left_eq box23817_12_gram10_right_eq box23817_12_gram11_checked box23817_12_gram40_checked

def box23817_12_gram0 : Tree 12 := .split 2 0xb0628531 0 7 (135777929211755) box23817_12_gram1 box23817_12_gram10
private theorem box23817_12_gram0_checked : box23817_12_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_start = true :=
  Tree.checkToFrom_split_eq box23817_12_gram0_run box23817_12_gram0_left_eq box23817_12_gram0_right_eq box23817_12_gram1_checked box23817_12_gram10_checked

def box23817_12 : CoherenceTree 12 := .box box23817_12_gram0

theorem box23817_12_checked : box23817_12.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23817_12_gram0)
    box23817_12_start_eq box23817_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
