module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.box27943_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.box27943_14_gram24

/-! # Gram checks for row 27943 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27943_14_gram0 : Tree 12 := .split 11 0x21303210213032102130321021303210ba9521303210 3 11 (-119053892000608) box27943_14_gram1 box27943_14_gram24
private theorem box27943_14_gram0_checked : box27943_14_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_start = true :=
  Tree.checkToFrom_split_eq box27943_14_gram0_run box27943_14_gram0_left_eq box27943_14_gram0_right_eq box27943_14_gram1_checked box27943_14_gram24_checked

def box27943_14 : CoherenceTree 12 := .box box27943_14_gram0

theorem box27943_14_checked : box27943_14.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27943_14_gram0)
    box27943_14_start_eq box27943_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
