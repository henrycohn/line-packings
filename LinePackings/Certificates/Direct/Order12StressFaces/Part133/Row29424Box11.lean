module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.box29424_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.box29424_11_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.box29424_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.box29424_11_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.box29424_11_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.box29424_11_gram56

/-! # Gram checks for row 29424 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_11_gram37 : Tree 12 := .split 4 0x8760617476426042 0 8 (188004715020275) box29424_11_gram38 box29424_11_gram47
private theorem box29424_11_gram37_checked : box29424_11_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram37_run box29424_11_gram37_left_eq box29424_11_gram37_right_eq box29424_11_gram38_checked box29424_11_gram47_checked

def box29424_11_gram35 : Tree 12 := .split 0 0x0 2 4 (-136499348166745) box29424_11_gram36 box29424_11_gram37
private theorem box29424_11_gram35_checked : box29424_11_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram35_run box29424_11_gram35_left_eq box29424_11_gram35_right_eq box29424_11_gram36_checked box29424_11_gram37_checked

def box29424_11_gram15 : Tree 12 := .split 1 0x3240 0 8 (167788316018843) box29424_11_gram16 box29424_11_gram35
private theorem box29424_11_gram15_checked : box29424_11_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram15_run box29424_11_gram15_left_eq box29424_11_gram15_right_eq box29424_11_gram16_checked box29424_11_gram35_checked

def box29424_11_gram14 : Tree 12 := .split 0 0x0 2 4 (-102676686266861) box29424_11_gram15 box29424_11_gram56
private theorem box29424_11_gram14_checked : box29424_11_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram14_run box29424_11_gram14_left_eq box29424_11_gram14_right_eq box29424_11_gram15_checked box29424_11_gram56_checked

def box29424_11_gram0 : Tree 12 := .split 3 0x734071407130 0 8 (127355518015980) box29424_11_gram1 box29424_11_gram14
private theorem box29424_11_gram0_checked : box29424_11_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_start = true :=
  Tree.checkToFrom_split_eq box29424_11_gram0_run box29424_11_gram0_left_eq box29424_11_gram0_right_eq box29424_11_gram1_checked box29424_11_gram14_checked

def box29424_11 : CoherenceTree 12 := .box box29424_11_gram0

theorem box29424_11_checked : box29424_11.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29424_11_gram0)
    box29424_11_start_eq box29424_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
