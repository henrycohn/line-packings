module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.box27141_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.box27141_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.box27141_10_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.box27141_10_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box10.box27141_10_gram64

/-! # Gram checks for row 27141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_10_gram25 : Tree 12 := .split 3 0x86b998b1b165 4 6 (-52343422785431) box27141_10_gram26 box27141_10_gram45
private theorem box27141_10_gram25_checked : box27141_10_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27141_10_gram25_run box27141_10_gram25_left_eq box27141_10_gram25_right_eq box27141_10_gram26_checked box27141_10_gram45_checked

def box27141_10_gram24 : Tree 12 := .split 0 0x0 1 6 (163038303686166) box27141_10_gram25 box27141_10_gram64
private theorem box27141_10_gram24_checked : box27141_10_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram24_run box27141_10_gram24_left_eq box27141_10_gram24_right_eq box27141_10_gram25_checked box27141_10_gram64_checked

def box27141_10_gram22 : Tree 12 := .split 1 0xb691 4 6 (-80281126706611) box27141_10_gram23 box27141_10_gram24
private theorem box27141_10_gram22_checked : box27141_10_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_10_gram22_run box27141_10_gram22_left_eq box27141_10_gram22_right_eq box27141_10_gram23_checked box27141_10_gram24_checked

def box27141_10_gram0 : Tree 12 := .split 13 0x32102130321064a92130321042a663a4a04398b1b04190412130 1 6 (118224929257558) box27141_10_gram1 box27141_10_gram22
private theorem box27141_10_gram0_checked : box27141_10_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_10_start = true :=
  Tree.checkToFrom_split_eq box27141_10_gram0_run box27141_10_gram0_left_eq box27141_10_gram0_right_eq box27141_10_gram1_checked box27141_10_gram22_checked

def box27141_10 : CoherenceTree 12 := .box box27141_10_gram0

theorem box27141_10_checked : box27141_10.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27141_10_gram0)
    box27141_10_start_eq box27141_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
