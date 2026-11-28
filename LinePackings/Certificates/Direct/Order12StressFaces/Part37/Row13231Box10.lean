module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.box13231_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.box13231_10_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.box13231_10_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.box13231_10_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.box13231_10_gram70

/-! # Gram checks for row 13231 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box13231_10_gram20 : Tree 12 := .split 2 0x64977584 3 4 (68964585593736) box13231_10_gram21 box13231_10_gram44
private theorem box13231_10_gram20_checked : box13231_10_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram20_run box13231_10_gram20_left_eq box13231_10_gram20_right_eq box13231_10_gram21_checked box13231_10_gram44_checked

def box13231_10_gram19 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box13231_10_gram20 box13231_10_gram63
private theorem box13231_10_gram19_checked : box13231_10_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram19_run box13231_10_gram19_left_eq box13231_10_gram19_right_eq box13231_10_gram20_checked box13231_10_gram63_checked

def box13231_10_gram18 : Tree 12 := .split 0 0x0 3 4 (113523452323222) box13231_10_gram19 box13231_10_gram70
private theorem box13231_10_gram18_checked : box13231_10_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram18_run box13231_10_gram18_left_eq box13231_10_gram18_right_eq box13231_10_gram19_checked box13231_10_gram70_checked

def box13231_10_gram0 : Tree 12 := .split 8 0x2130321021303210213032102130b697 4 7 (-116128698489512) box13231_10_gram1 box13231_10_gram18
private theorem box13231_10_gram0_checked : box13231_10_gram0.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_start = true :=
  Tree.checkToFrom_split_eq box13231_10_gram0_run box13231_10_gram0_left_eq box13231_10_gram0_right_eq box13231_10_gram1_checked box13231_10_gram18_checked

def box13231_10 : CoherenceTree 12 := .box box13231_10_gram0

theorem box13231_10_checked : box13231_10.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13231Pattern) (s := row13231Orientation.signs) (cuts := row13231Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13231_10_gram0)
    box13231_10_start_eq box13231_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
