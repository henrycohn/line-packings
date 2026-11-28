module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box09.box9447_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box09.box9447_9_gram24

/-! # Gram checks for row 9447 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box9447_9_gram0 : Tree 12 := .split 15 0x403143104031431040314310b4924031326096b8a3768763b26343616031 7 8 (117210918677219) box9447_9_gram1 box9447_9_gram24
private theorem box9447_9_gram0_checked : box9447_9_gram0.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_start = true :=
  Tree.checkToFrom_split_eq box9447_9_gram0_run box9447_9_gram0_left_eq box9447_9_gram0_right_eq box9447_9_gram1_checked box9447_9_gram24_checked

def box9447_9 : CoherenceTree 12 := .box box9447_9_gram0

theorem box9447_9_checked : box9447_9.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9447Pattern) (s := row9447Orientation.signs) (cuts := row9447Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9447_9_gram0)
    box9447_9_start_eq box9447_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
