module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.box30327_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.box30327_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.box30327_12_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box12.box30327_12_gram50

/-! # Gram checks for row 30327 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30327_12_gram24 : Tree 12 := .split 0 0x0 0 5 (163089952817594) box30327_12_gram25 box30327_12_gram50
private theorem box30327_12_gram24_checked : box30327_12_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram24_run box30327_12_gram24_left_eq box30327_12_gram24_right_eq box30327_12_gram25_checked box30327_12_gram50_checked

def box30327_12_gram14 : Tree 12 := .split 1 0x4051 0 8 (117589355706549) box30327_12_gram15 box30327_12_gram24
private theorem box30327_12_gram14_checked : box30327_12_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_12_gram14_run box30327_12_gram14_left_eq box30327_12_gram14_right_eq box30327_12_gram15_checked box30327_12_gram24_checked

def box30327_12_gram0 : Tree 12 := .split 8 0x218553b8a3b781b582a542a5a18565a2 0 5 (117589355706549) box30327_12_gram1 box30327_12_gram14
private theorem box30327_12_gram0_checked : box30327_12_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_12_start = true :=
  Tree.checkToFrom_split_eq box30327_12_gram0_run box30327_12_gram0_left_eq box30327_12_gram0_right_eq box30327_12_gram1_checked box30327_12_gram14_checked

def box30327_12 : CoherenceTree 12 := .box box30327_12_gram0

theorem box30327_12_checked : box30327_12.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30327_12_gram0)
    box30327_12_start_eq box30327_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
