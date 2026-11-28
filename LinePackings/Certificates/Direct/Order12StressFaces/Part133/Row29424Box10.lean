module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.box29424_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.box29424_10_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.box29424_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.box29424_10_gram56

/-! # Gram checks for row 29424 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_10_gram15 : Tree 12 := .split 1 0x3240 0 8 (166867692188148) box29424_10_gram16 box29424_10_gram35
private theorem box29424_10_gram15_checked : box29424_10_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram15_run box29424_10_gram15_left_eq box29424_10_gram15_right_eq box29424_10_gram16_checked box29424_10_gram35_checked

def box29424_10_gram14 : Tree 12 := .split 0 0x0 2 4 (-102570999380163) box29424_10_gram15 box29424_10_gram56
private theorem box29424_10_gram14_checked : box29424_10_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram14_run box29424_10_gram14_left_eq box29424_10_gram14_right_eq box29424_10_gram15_checked box29424_10_gram56_checked

def box29424_10_gram0 : Tree 12 := .split 2 0x71407130 0 8 (125883706261522) box29424_10_gram1 box29424_10_gram14
private theorem box29424_10_gram0_checked : box29424_10_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_start = true :=
  Tree.checkToFrom_split_eq box29424_10_gram0_run box29424_10_gram0_left_eq box29424_10_gram0_right_eq box29424_10_gram1_checked box29424_10_gram14_checked

def box29424_10 : CoherenceTree 12 := .box box29424_10_gram0

theorem box29424_10_checked : box29424_10.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29424_10_gram0)
    box29424_10_start_eq box29424_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
