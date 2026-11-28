module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.box11395_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.box11395_13_gram28

/-! # Gram checks for row 11395 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11395_13_gram0 : Tree 12 := .split 8 0x814343817081a1834253814363724381 3 6 (71047258992863) box11395_13_gram1 box11395_13_gram28
private theorem box11395_13_gram0_checked : box11395_13_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_start = true :=
  Tree.checkToFrom_split_eq box11395_13_gram0_run box11395_13_gram0_left_eq box11395_13_gram0_right_eq box11395_13_gram1_checked box11395_13_gram28_checked

def box11395_13 : CoherenceTree 12 := .box box11395_13_gram0

theorem box11395_13_checked : box11395_13.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11395_13_gram0)
    box11395_13_start_eq box11395_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
