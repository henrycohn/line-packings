module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.box30336_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.box30336_8_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.box30336_8_gram34

/-! # Gram checks for row 30336 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30336_8_gram6 : Tree 12 := .split 2 0x7194a974 7 8 (114671920349500) box30336_8_gram7 box30336_8_gram34
private theorem box30336_8_gram6_checked : box30336_8_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_8_gram6_run box30336_8_gram6_left_eq box30336_8_gram6_right_eq box30336_8_gram7_checked box30336_8_gram34_checked

def box30336_8_gram0 : Tree 12 := .split 7 0x60323260603291b482a392637263 4 7 (-114671920349500) box30336_8_gram1 box30336_8_gram6
private theorem box30336_8_gram0_checked : box30336_8_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_start = true :=
  Tree.checkToFrom_split_eq box30336_8_gram0_run box30336_8_gram0_left_eq box30336_8_gram0_right_eq box30336_8_gram1_checked box30336_8_gram6_checked

def box30336_8 : CoherenceTree 12 := .box box30336_8_gram0

theorem box30336_8_checked : box30336_8.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30336_8_gram0)
    box30336_8_start_eq box30336_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
