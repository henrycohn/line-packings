module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.box27689_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.box27689_9_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.box27689_9_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.box27689_9_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box09.box27689_9_gram72

/-! # Gram checks for row 27689 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27689_9_gram29 : Tree 12 := .split 0 0x0 3 7 (72551732516032) box27689_9_gram30 box27689_9_gram49
private theorem box27689_9_gram29_checked : box27689_9_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram29_run box27689_9_gram29_left_eq box27689_9_gram29_right_eq box27689_9_gram30_checked box27689_9_gram49_checked

def box27689_9_gram5 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27689_9_gram6 box27689_9_gram29
private theorem box27689_9_gram5_checked : box27689_9_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_9_gram5_run box27689_9_gram5_left_eq box27689_9_gram5_right_eq box27689_9_gram6_checked box27689_9_gram29_checked

def box27689_9_gram4 : Tree 12 := .split 0 0x0 3 7 (117528569079968) box27689_9_gram5 box27689_9_gram72
private theorem box27689_9_gram4_checked : box27689_9_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_9_gram4_run box27689_9_gram4_left_eq box27689_9_gram4_right_eq box27689_9_gram5_checked box27689_9_gram72_checked

def box27689_9_gram0 : Tree 12 := .split 6 0x76b2b27676b26487b2764390 1 7 (-114872357371954) box27689_9_gram1 box27689_9_gram4
private theorem box27689_9_gram0_checked : box27689_9_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_9_start = true :=
  Tree.checkToFrom_split_eq box27689_9_gram0_run box27689_9_gram0_left_eq box27689_9_gram0_right_eq box27689_9_gram1_checked box27689_9_gram4_checked

def box27689_9 : CoherenceTree 12 := .box box27689_9_gram0

theorem box27689_9_checked : box27689_9.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27689_9_gram0)
    box27689_9_start_eq box27689_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
