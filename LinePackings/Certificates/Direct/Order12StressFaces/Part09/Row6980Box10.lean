module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.box6980_10_gram74

/-! # Gram checks for row 6980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_10_gram22 : Tree 12 := .split 4 0x9043904164314031 1 5 (-8775164757382) box6980_10_gram23 box6980_10_gram44
private theorem box6980_10_gram22_checked : box6980_10_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram22_run box6980_10_gram22_left_eq box6980_10_gram22_right_eq box6980_10_gram23_checked box6980_10_gram44_checked

def box6980_10_gram21 : Tree 12 := .split 9 0x827072512170725121707063765172515163 3 4 (69045461318199) box6980_10_gram22 box6980_10_gram53
private theorem box6980_10_gram21_checked : box6980_10_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram21_run box6980_10_gram21_left_eq box6980_10_gram21_right_eq box6980_10_gram22_checked box6980_10_gram53_checked

def box6980_10_gram20 : Tree 12 := .split 0 0x0 3 5 (-77895372422534) box6980_10_gram21 box6980_10_gram56
private theorem box6980_10_gram20_checked : box6980_10_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram20_run box6980_10_gram20_left_eq box6980_10_gram20_right_eq box6980_10_gram21_checked box6980_10_gram56_checked

def box6980_10_gram19 : Tree 12 := .split 0 0x0 1 5 (26037421898433) box6980_10_gram20 box6980_10_gram73
private theorem box6980_10_gram19_checked : box6980_10_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram19_run box6980_10_gram19_left_eq box6980_10_gram19_right_eq box6980_10_gram20_checked box6980_10_gram73_checked

def box6980_10_gram18 : Tree 12 := .split 19 0x7261762121303261321021303210326121303210326121303210326121303210547132612130 3 4 (113685203772148) box6980_10_gram19 box6980_10_gram74
private theorem box6980_10_gram18_checked : box6980_10_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_10_gram18_run box6980_10_gram18_left_eq box6980_10_gram18_right_eq box6980_10_gram19_checked box6980_10_gram74_checked

def box6980_10_gram0 : Tree 12 := .split 1 0x9586 1 5 (-35359697127343) box6980_10_gram1 box6980_10_gram18
private theorem box6980_10_gram0_checked : box6980_10_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_start = true :=
  Tree.checkToFrom_split_eq box6980_10_gram0_run box6980_10_gram0_left_eq box6980_10_gram0_right_eq box6980_10_gram1_checked box6980_10_gram18_checked

def box6980_10 : CoherenceTree 12 := .box box6980_10_gram0

theorem box6980_10_checked : box6980_10.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box6980_10_gram0)
    box6980_10_start_eq box6980_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
