module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.box12134_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.box12134_10_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.box12134_10_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.box12134_10_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.box12134_10_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.box12134_10_gram222

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_10_gram39 : Tree 12 := .split 0 0x0 9 10 (116128698489512) box12134_10_gram40 box12134_10_gram83
private theorem box12134_10_gram39_checked : box12134_10_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram39_run box12134_10_gram39_left_eq box12134_10_gram39_right_eq box12134_10_gram40_checked box12134_10_gram83_checked

def box12134_10_gram1 : Tree 12 := .split 0 0x0 3 10 (-116128698489512) box12134_10_gram2 box12134_10_gram39
private theorem box12134_10_gram1_checked : box12134_10_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram1_run box12134_10_gram1_left_eq box12134_10_gram1_right_eq box12134_10_gram2_checked box12134_10_gram39_checked

def box12134_10_gram148 : Tree 12 := .split 0 0x0 9 10 (116128698489512) box12134_10_gram149 box12134_10_gram222
private theorem box12134_10_gram148_checked : box12134_10_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram116_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram148_run box12134_10_gram148_left_eq box12134_10_gram148_right_eq box12134_10_gram149_checked box12134_10_gram222_checked

def box12134_10_gram116 : Tree 12 := .split 1 0x5398 3 10 (-116128698489512) box12134_10_gram117 box12134_10_gram148
private theorem box12134_10_gram116_checked : box12134_10_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram116_run box12134_10_gram116_left_eq box12134_10_gram116_right_eq box12134_10_gram117_checked box12134_10_gram148_checked

def box12134_10_gram0 : Tree 12 := .split 13 0x321021303210213032102130a8b596b586b592b5b76565b24371 3 9 (116128698489512) box12134_10_gram1 box12134_10_gram116
private theorem box12134_10_gram0_checked : box12134_10_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_start = true :=
  Tree.checkToFrom_split_eq box12134_10_gram0_run box12134_10_gram0_left_eq box12134_10_gram0_right_eq box12134_10_gram1_checked box12134_10_gram116_checked

def box12134_10 : CoherenceTree 12 := .box box12134_10_gram0

theorem box12134_10_checked : box12134_10.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12134_10_gram0)
    box12134_10_start_eq box12134_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
