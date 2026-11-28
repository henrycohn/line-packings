module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.box29424_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.box29424_12_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.box29424_12_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.box29424_12_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.box29424_12_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.box29424_12_gram66

/-! # Gram checks for row 29424 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_12_gram41 : Tree 12 := .split 2 0x76426042 0 8 (188649223138224) box29424_12_gram42 box29424_12_gram53
private theorem box29424_12_gram41_checked : box29424_12_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram41_run box29424_12_gram41_left_eq box29424_12_gram41_right_eq box29424_12_gram42_checked box29424_12_gram53_checked

def box29424_12_gram39 : Tree 12 := .split 0 0x0 2 4 (-135956630743118) box29424_12_gram40 box29424_12_gram41
private theorem box29424_12_gram39_checked : box29424_12_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram39_run box29424_12_gram39_left_eq box29424_12_gram39_right_eq box29424_12_gram40_checked box29424_12_gram41_checked

def box29424_12_gram17 : Tree 12 := .split 1 0x3240 0 8 (168707896347808) box29424_12_gram18 box29424_12_gram39
private theorem box29424_12_gram17_checked : box29424_12_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram17_run box29424_12_gram17_left_eq box29424_12_gram17_right_eq box29424_12_gram18_checked box29424_12_gram39_checked

def box29424_12_gram16 : Tree 12 := .split 0 0x0 2 4 (-102775634401216) box29424_12_gram17 box29424_12_gram66
private theorem box29424_12_gram16_checked : box29424_12_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram16_run box29424_12_gram16_left_eq box29424_12_gram16_right_eq box29424_12_gram17_checked box29424_12_gram66_checked

def box29424_12_gram0 : Tree 12 := .split 2 0x71407130 0 8 (128825242766977) box29424_12_gram1 box29424_12_gram16
private theorem box29424_12_gram0_checked : box29424_12_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_start = true :=
  Tree.checkToFrom_split_eq box29424_12_gram0_run box29424_12_gram0_left_eq box29424_12_gram0_right_eq box29424_12_gram1_checked box29424_12_gram16_checked

def box29424_12 : CoherenceTree 12 := .box box29424_12_gram0

theorem box29424_12_checked : box29424_12.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29424_12_gram0)
    box29424_12_start_eq box29424_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
