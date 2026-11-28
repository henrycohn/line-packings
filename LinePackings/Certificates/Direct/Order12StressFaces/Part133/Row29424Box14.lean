module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.box29424_14_gram92

/-! # Gram checks for row 29424 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_14_gram49 : Tree 12 := .split 2 0x76426042 0 8 (189935907260234) box29424_14_gram50 box29424_14_gram63
private theorem box29424_14_gram49_checked : box29424_14_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram49_run box29424_14_gram49_left_eq box29424_14_gram49_right_eq box29424_14_gram50_checked box29424_14_gram63_checked

def box29424_14_gram47 : Tree 12 := .split 0 0x0 2 4 (-134879941671468) box29424_14_gram48 box29424_14_gram49
private theorem box29424_14_gram47_checked : box29424_14_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram47_run box29424_14_gram47_left_eq box29424_14_gram47_right_eq box29424_14_gram48_checked box29424_14_gram49_checked

def box29424_14_gram25 : Tree 12 := .split 1 0x3240 0 8 (170542392777963) box29424_14_gram26 box29424_14_gram47
private theorem box29424_14_gram25_checked : box29424_14_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram25_run box29424_14_gram25_left_eq box29424_14_gram25_right_eq box29424_14_gram26_checked box29424_14_gram47_checked

def box29424_14_gram80 : Tree 12 := .split 1 0x8462 0 8 (170542392777963) box29424_14_gram81 box29424_14_gram92
private theorem box29424_14_gram80_checked : box29424_14_gram80.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram80_run box29424_14_gram80_left_eq box29424_14_gram80_right_eq box29424_14_gram81_checked box29424_14_gram92_checked

def box29424_14_gram24 : Tree 12 := .split 0 0x0 2 4 (-102952171314187) box29424_14_gram25 box29424_14_gram80
private theorem box29424_14_gram24_checked : box29424_14_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram24_run box29424_14_gram24_left_eq box29424_14_gram24_right_eq box29424_14_gram25_checked box29424_14_gram80_checked

def box29424_14_gram0 : Tree 12 := .split 2 0x71407130 0 8 (131755363813420) box29424_14_gram1 box29424_14_gram24
private theorem box29424_14_gram0_checked : box29424_14_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_start = true :=
  Tree.checkToFrom_split_eq box29424_14_gram0_run box29424_14_gram0_left_eq box29424_14_gram0_right_eq box29424_14_gram1_checked box29424_14_gram24_checked

def box29424_14 : CoherenceTree 12 := .box box29424_14_gram0

theorem box29424_14_checked : box29424_14.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29424_14_gram0)
    box29424_14_start_eq box29424_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
