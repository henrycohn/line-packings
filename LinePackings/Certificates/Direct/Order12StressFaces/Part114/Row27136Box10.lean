module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.box27136_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.box27136_10_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.box27136_10_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.box27136_10_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.box27136_10_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.box27136_10_gram76

/-! # Gram checks for row 27136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_10_gram51 : Tree 12 := .split 0 0x0 3 7 (140631616471862) box27136_10_gram52 box27136_10_gram59
private theorem box27136_10_gram51_checked : box27136_10_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram51_run box27136_10_gram51_left_eq box27136_10_gram51_right_eq box27136_10_gram52_checked box27136_10_gram59_checked

def box27136_10_gram23 : Tree 12 := .split 0 0x0 4 7 (-53587141621863) box27136_10_gram24 box27136_10_gram51
private theorem box27136_10_gram23_checked : box27136_10_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram23_run box27136_10_gram23_left_eq box27136_10_gram23_right_eq box27136_10_gram24_checked box27136_10_gram51_checked

def box27136_10_gram22 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (163038303686166) box27136_10_gram23 box27136_10_gram76
private theorem box27136_10_gram22_checked : box27136_10_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram22_run box27136_10_gram22_left_eq box27136_10_gram22_right_eq box27136_10_gram23_checked box27136_10_gram76_checked

def box27136_10_gram20 : Tree 12 := .split 0 0x0 4 7 (-82768564379476) box27136_10_gram21 box27136_10_gram22
private theorem box27136_10_gram20_checked : box27136_10_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram20_run box27136_10_gram20_left_eq box27136_10_gram20_right_eq box27136_10_gram21_checked box27136_10_gram22_checked

def box27136_10_gram0 : Tree 12 := .split 18 0x2130321092767692213032109276a6974297719454a350a3ba53a0438491904121303210 3 7 (118224929257558) box27136_10_gram1 box27136_10_gram20
private theorem box27136_10_gram0_checked : box27136_10_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_start = true :=
  Tree.checkToFrom_split_eq box27136_10_gram0_run box27136_10_gram0_left_eq box27136_10_gram0_right_eq box27136_10_gram1_checked box27136_10_gram20_checked

def box27136_10 : CoherenceTree 12 := .box box27136_10_gram0

theorem box27136_10_checked : box27136_10.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27136_10_gram0)
    box27136_10_start_eq box27136_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
