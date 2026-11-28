module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.box29424_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.box29424_8_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.box29424_8_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.box29424_8_gram48

/-! # Gram checks for row 29424 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_8_gram13 : Tree 12 := .split 1 0x3240 0 8 (164989643171471) box29424_8_gram14 box29424_8_gram29
private theorem box29424_8_gram13_checked : box29424_8_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram13_run box29424_8_gram13_left_eq box29424_8_gram13_right_eq box29424_8_gram14_checked box29424_8_gram29_checked

def box29424_8_gram12 : Tree 12 := .split 0 0x0 2 4 (-102340453267250) box29424_8_gram13 box29424_8_gram48
private theorem box29424_8_gram12_checked : box29424_8_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram12_run box29424_8_gram12_left_eq box29424_8_gram12_right_eq box29424_8_gram13_checked box29424_8_gram48_checked

def box29424_8_gram0 : Tree 12 := .split 2 0x71407130 0 8 (122866480042034) box29424_8_gram1 box29424_8_gram12
private theorem box29424_8_gram0_checked : box29424_8_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_start = true :=
  Tree.checkToFrom_split_eq box29424_8_gram0_run box29424_8_gram0_left_eq box29424_8_gram0_right_eq box29424_8_gram1_checked box29424_8_gram12_checked

def box29424_8 : CoherenceTree 12 := .box box29424_8_gram0

theorem box29424_8_checked : box29424_8.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29424_8_gram0)
    box29424_8_start_eq box29424_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
