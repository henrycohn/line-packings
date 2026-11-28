module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.box29512_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.box29512_11_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.box29512_11_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.box29512_11_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.box29512_11_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.box29512_11_gram130

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_11_gram65 : Tree 12 := .split 1 0x8340 4 8 (-94017899261327) box29512_11_gram66 box29512_11_gram107
private theorem box29512_11_gram65_checked : box29512_11_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram65_run box29512_11_gram65_left_eq box29512_11_gram65_right_eq box29512_11_gram66_checked box29512_11_gram107_checked

def box29512_11_gram55 : Tree 12 := .split 0 0x0 0 8 (163571857746970) box29512_11_gram56 box29512_11_gram65
private theorem box29512_11_gram55_checked : box29512_11_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram55_run box29512_11_gram55_left_eq box29512_11_gram55_right_eq box29512_11_gram56_checked box29512_11_gram65_checked

def box29512_11_gram54 : Tree 12 := .split 0 0x0 4 8 (-71177256309251) box29512_11_gram55 box29512_11_gram130
private theorem box29512_11_gram54_checked : box29512_11_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram54_run box29512_11_gram54_left_eq box29512_11_gram54_right_eq box29512_11_gram55_checked box29512_11_gram130_checked

def box29512_11_gram46 : Tree 12 := .split 0 0x0 0 8 (118922601472234) box29512_11_gram47 box29512_11_gram54
private theorem box29512_11_gram46_checked : box29512_11_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram46_run box29512_11_gram46_left_eq box29512_11_gram46_right_eq box29512_11_gram47_checked box29512_11_gram54_checked

def box29512_11_gram0 : Tree 12 := .split 11 0xa740a98654a3a253a153a04342703270734071407310 4 8 (-116858542213403) box29512_11_gram1 box29512_11_gram46
private theorem box29512_11_gram0_checked : box29512_11_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_start = true :=
  Tree.checkToFrom_split_eq box29512_11_gram0_run box29512_11_gram0_left_eq box29512_11_gram0_right_eq box29512_11_gram1_checked box29512_11_gram46_checked

def box29512_11 : CoherenceTree 12 := .box box29512_11_gram0

theorem box29512_11_checked : box29512_11.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29512_11_gram0)
    box29512_11_start_eq box29512_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
