module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.box6980_11_gram80

/-! # Gram checks for row 6980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_11_gram22 : Tree 12 := .split 1 0x4031 1 5 (-9247476002564) box6980_11_gram23 box6980_11_gram46
private theorem box6980_11_gram22_checked : box6980_11_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram22_run box6980_11_gram22_left_eq box6980_11_gram22_right_eq box6980_11_gram23_checked box6980_11_gram46_checked

def box6980_11_gram21 : Tree 12 := .split 21 0xb28665218270217050866083867381637063507276517251652121708673706361535361765172515163 3 4 (69636031779208) box6980_11_gram22 box6980_11_gram57
private theorem box6980_11_gram21_checked : box6980_11_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram21_run box6980_11_gram21_left_eq box6980_11_gram21_right_eq box6980_11_gram22_checked box6980_11_gram57_checked

def box6980_11_gram20 : Tree 12 := .split 0 0x0 3 5 (-77935338845132) box6980_11_gram21 box6980_11_gram60
private theorem box6980_11_gram20_checked : box6980_11_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram20_run box6980_11_gram20_left_eq box6980_11_gram20_right_eq box6980_11_gram21_checked box6980_11_gram60_checked

def box6980_11_gram19 : Tree 12 := .split 2 0x64314031 1 5 (26188945675360) box6980_11_gram20 box6980_11_gram79
private theorem box6980_11_gram19_checked : box6980_11_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram19_run box6980_11_gram19_left_eq box6980_11_gram19_right_eq box6980_11_gram20_checked box6980_11_gram79_checked

def box6980_11_gram18 : Tree 12 := .split 19 0x7261762121303210326121303210326121303210326121303210326121303210547132612130 3 4 (113776093153319) box6980_11_gram19 box6980_11_gram80
private theorem box6980_11_gram18_checked : box6980_11_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram18_run box6980_11_gram18_left_eq box6980_11_gram18_right_eq box6980_11_gram19_checked box6980_11_gram80_checked

def box6980_11_gram0 : Tree 12 := .split 1 0x9586 1 5 (-34740350728835) box6980_11_gram1 box6980_11_gram18
private theorem box6980_11_gram0_checked : box6980_11_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_start = true :=
  Tree.checkToFrom_split_eq box6980_11_gram0_run box6980_11_gram0_left_eq box6980_11_gram0_right_eq box6980_11_gram1_checked box6980_11_gram18_checked

def box6980_11 : CoherenceTree 12 := .box box6980_11_gram0

theorem box6980_11_checked : box6980_11.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box6980_11_gram0)
    box6980_11_start_eq box6980_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
