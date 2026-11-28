module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.box30336_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.box30336_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.box30336_14_gram44

/-! # Gram checks for row 30336 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30336_14_gram6 : Tree 12 := .split 0 0x0 7 8 (115280204358797) box30336_14_gram7 box30336_14_gram44
private theorem box30336_14_gram6_checked : box30336_14_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram6_run box30336_14_gram6_left_eq box30336_14_gram6_right_eq box30336_14_gram7_checked box30336_14_gram44_checked

def box30336_14_gram0 : Tree 12 := .split 3 0x91b482a37263 4 7 (-115280204358798) box30336_14_gram1 box30336_14_gram6
private theorem box30336_14_gram0_checked : box30336_14_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_start = true :=
  Tree.checkToFrom_split_eq box30336_14_gram0_run box30336_14_gram0_left_eq box30336_14_gram0_right_eq box30336_14_gram1_checked box30336_14_gram6_checked

def box30336_14 : CoherenceTree 12 := .box box30336_14_gram0

theorem box30336_14_checked : box30336_14.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30336_14_gram0)
    box30336_14_start_eq box30336_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
