module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.box29512_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.box29512_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.box29512_12_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.box29512_12_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.box29512_12_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.box29512_12_gram150

/-! # Gram checks for row 29512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_12_gram65 : Tree 12 := .split 1 0x8340 4 8 (-94839057151027) box29512_12_gram66 box29512_12_gram117
private theorem box29512_12_gram65_checked : box29512_12_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram65_run box29512_12_gram65_left_eq box29512_12_gram65_right_eq box29512_12_gram66_checked box29512_12_gram117_checked

def box29512_12_gram55 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box29512_12_gram56 box29512_12_gram65
private theorem box29512_12_gram55_checked : box29512_12_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram55_run box29512_12_gram55_left_eq box29512_12_gram55_right_eq box29512_12_gram56_checked box29512_12_gram65_checked

def box29512_12_gram54 : Tree 12 := .split 0 0x0 4 8 (-72088758595504) box29512_12_gram55 box29512_12_gram150
private theorem box29512_12_gram54_checked : box29512_12_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram54_run box29512_12_gram54_left_eq box29512_12_gram54_right_eq box29512_12_gram55_checked box29512_12_gram150_checked

def box29512_12_gram46 : Tree 12 := .split 0 0x0 0 8 (119621583717204) box29512_12_gram47 box29512_12_gram54
private theorem box29512_12_gram46_checked : box29512_12_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram46_run box29512_12_gram46_left_eq box29512_12_gram46_right_eq box29512_12_gram47_checked box29512_12_gram54_checked

def box29512_12_gram0 : Tree 12 := .split 10 0xa740ba86a986a153a04342703270734071407310 4 8 (-117589355706549) box29512_12_gram1 box29512_12_gram46
private theorem box29512_12_gram0_checked : box29512_12_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_start = true :=
  Tree.checkToFrom_split_eq box29512_12_gram0_run box29512_12_gram0_left_eq box29512_12_gram0_right_eq box29512_12_gram1_checked box29512_12_gram46_checked

def box29512_12 : CoherenceTree 12 := .box box29512_12_gram0

theorem box29512_12_checked : box29512_12.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29512_12_gram0)
    box29512_12_start_eq box29512_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
