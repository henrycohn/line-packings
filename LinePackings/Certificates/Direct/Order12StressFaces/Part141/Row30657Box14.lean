module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box14.box30657_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Box14.box30657_14_gram6

/-! # Gram checks for row 30657 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30657_14_gram0 : Tree 12 := .split 6 0x84a7a4b782ba73a9a4b85396 6 7 (80461204317853) box30657_14_gram1 box30657_14_gram6
private theorem box30657_14_gram0_checked : box30657_14_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_14_start = true :=
  Tree.checkToFrom_split_eq box30657_14_gram0_run box30657_14_gram0_left_eq box30657_14_gram0_right_eq box30657_14_gram1_checked box30657_14_gram6_checked

def box30657_14 : CoherenceTree 12 := .box box30657_14_gram0

theorem box30657_14_checked : box30657_14.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30657_14_gram0)
    box30657_14_start_eq box30657_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
