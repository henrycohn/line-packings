module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.box29424_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.box29424_9_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.box29424_9_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.box29424_9_gram50

/-! # Gram checks for row 29424 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_9_gram13 : Tree 12 := .split 0 0x0 0 8 (165946351861688) box29424_9_gram14 box29424_9_gram31
private theorem box29424_9_gram13_checked : box29424_9_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram13_run box29424_9_gram13_left_eq box29424_9_gram13_right_eq box29424_9_gram14_checked box29424_9_gram31_checked

def box29424_9_gram12 : Tree 12 := .split 0 0x0 2 4 (-102458838509191) box29424_9_gram13 box29424_9_gram50
private theorem box29424_9_gram12_checked : box29424_9_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram12_run box29424_9_gram12_left_eq box29424_9_gram12_right_eq box29424_9_gram13_checked box29424_9_gram50_checked

def box29424_9_gram0 : Tree 12 := .split 3 0x734071407130 0 8 (124410461515535) box29424_9_gram1 box29424_9_gram12
private theorem box29424_9_gram0_checked : box29424_9_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_start = true :=
  Tree.checkToFrom_split_eq box29424_9_gram0_run box29424_9_gram0_left_eq box29424_9_gram0_right_eq box29424_9_gram1_checked box29424_9_gram12_checked

def box29424_9 : CoherenceTree 12 := .box box29424_9_gram0

theorem box29424_9_checked : box29424_9.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box29424_9_gram0)
    box29424_9_start_eq box29424_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
