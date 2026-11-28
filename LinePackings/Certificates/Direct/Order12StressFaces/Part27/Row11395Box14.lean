module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.box11395_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.box11395_14_gram32

/-! # Gram checks for row 11395 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11395_14_gram0 : Tree 12 := .split 10 0x7453814343817081a384a1844253814363724381 3 6 (73124469683986) box11395_14_gram1 box11395_14_gram32
private theorem box11395_14_gram0_checked : box11395_14_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_start = true :=
  Tree.checkToFrom_split_eq box11395_14_gram0_run box11395_14_gram0_left_eq box11395_14_gram0_right_eq box11395_14_gram1_checked box11395_14_gram32_checked

def box11395_14 : CoherenceTree 12 := .box box11395_14_gram0

theorem box11395_14_checked : box11395_14.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11395_14_gram0)
    box11395_14_start_eq box11395_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
