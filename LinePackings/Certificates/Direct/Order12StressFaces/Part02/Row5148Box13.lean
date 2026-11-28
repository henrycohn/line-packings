module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.box5148_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.box5148_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.box5148_13_gram34

/-! # Gram checks for row 5148 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5148_13_gram10 : Tree 12 := .split 14 0x32102130321032612130321032612130321032612130321032612130 3 10 (-86565624506368) box5148_13_gram11 box5148_13_gram34
private theorem box5148_13_gram10_checked : box5148_13_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram10_run box5148_13_gram10_left_eq box5148_13_gram10_right_eq box5148_13_gram11_checked box5148_13_gram34_checked

def box5148_13_gram0 : Tree 12 := .split 4 0x43814031a483a183 2 10 (118321138968950) box5148_13_gram1 box5148_13_gram10
private theorem box5148_13_gram0_checked : box5148_13_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_start = true :=
  Tree.checkToFrom_split_eq box5148_13_gram0_run box5148_13_gram0_left_eq box5148_13_gram0_right_eq box5148_13_gram1_checked box5148_13_gram10_checked

def box5148_13 : CoherenceTree 12 := .box box5148_13_gram0

theorem box5148_13_checked : box5148_13.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5148_13_gram0)
    box5148_13_start_eq box5148_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
