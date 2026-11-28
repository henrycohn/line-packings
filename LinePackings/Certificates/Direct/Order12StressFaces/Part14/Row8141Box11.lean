module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.box8141_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.box8141_11_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.box8141_11_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.box8141_11_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.box8141_11_gram74

/-! # Gram checks for row 8141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8141_11_gram32 : Tree 12 := .split 0 0x0 1 7 (50536047049395) box8141_11_gram33 box8141_11_gram50
private theorem box8141_11_gram32_checked : box8141_11_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram32_run box8141_11_gram32_left_eq box8141_11_gram32_right_eq box8141_11_gram33_checked box8141_11_gram50_checked

def box8141_11_gram31 : Tree 12 := .split 0 0x0 1 9 (163349396296535) box8141_11_gram32 box8141_11_gram65
private theorem box8141_11_gram31_checked : box8141_11_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram31_run box8141_11_gram31_left_eq box8141_11_gram31_right_eq box8141_11_gram32_checked box8141_11_gram65_checked

def box8141_11_gram30 : Tree 12 := .split 1 0x76b9 1 7 (75576123693693) box8141_11_gram31 box8141_11_gram74
private theorem box8141_11_gram30_checked : box8141_11_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram30_run box8141_11_gram30_left_eq box8141_11_gram30_right_eq box8141_11_gram31_checked box8141_11_gram74_checked

def box8141_11_gram0 : Tree 12 := .split 13 0x4021b398839785ba87b9a9b8b49872949674a174914251429042 1 9 (122089715930880) box8141_11_gram1 box8141_11_gram30
private theorem box8141_11_gram0_checked : box8141_11_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_start = true :=
  Tree.checkToFrom_split_eq box8141_11_gram0_run box8141_11_gram0_left_eq box8141_11_gram0_right_eq box8141_11_gram1_checked box8141_11_gram30_checked

def box8141_11 : CoherenceTree 12 := .box box8141_11_gram0

theorem box8141_11_checked : box8141_11.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box8141_11_gram0)
    box8141_11_start_eq box8141_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
