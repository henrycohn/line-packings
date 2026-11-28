module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.box29424_15_gram86

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_15_gram63 : Tree 12 := .split 2 0x81308320 2 4 (-118688066641648) box29424_15_gram64 box29424_15_gram79
private theorem box29424_15_gram63_checked : box29424_15_gram63.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram63_run box29424_15_gram63_left_eq box29424_15_gram63_right_eq box29424_15_gram64_checked box29424_15_gram79_checked

def box29424_15_gram49 : Tree 12 := .split 2 0x76426042 0 8 (190577630744687) box29424_15_gram50 box29424_15_gram63
private theorem box29424_15_gram49_checked : box29424_15_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram49_run box29424_15_gram49_left_eq box29424_15_gram49_right_eq box29424_15_gram50_checked box29424_15_gram63_checked

def box29424_15_gram47 : Tree 12 := .split 0 0x0 2 4 (-134346991464426) box29424_15_gram48 box29424_15_gram49
private theorem box29424_15_gram47_checked : box29424_15_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram47_run box29424_15_gram47_left_eq box29424_15_gram47_right_eq box29424_15_gram48_checked box29424_15_gram49_checked

def box29424_15_gram25 : Tree 12 := .split 1 0x3240 0 8 (171456403839935) box29424_15_gram26 box29424_15_gram47
private theorem box29424_15_gram25_checked : box29424_15_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram25_run box29424_15_gram25_left_eq box29424_15_gram25_right_eq box29424_15_gram26_checked box29424_15_gram47_checked

def box29424_15_gram24 : Tree 12 := .split 0 0x0 2 4 (-103029141818870) box29424_15_gram25 box29424_15_gram86
private theorem box29424_15_gram24_checked : box29424_15_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram24_run box29424_15_gram24_left_eq box29424_15_gram24_right_eq box29424_15_gram25_checked box29424_15_gram86_checked

def box29424_15_gram0 : Tree 12 := .split 3 0xb26171407130 0 8 (133213950030432) box29424_15_gram1 box29424_15_gram24
private theorem box29424_15_gram0_checked : box29424_15_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_start = true :=
  Tree.checkToFrom_split_eq box29424_15_gram0_run box29424_15_gram0_left_eq box29424_15_gram0_right_eq box29424_15_gram1_checked box29424_15_gram24_checked

def box29424_15 : CoherenceTree 12 := .box box29424_15_gram0

theorem box29424_15_checked : box29424_15.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29424_15_gram0)
    box29424_15_start_eq box29424_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
