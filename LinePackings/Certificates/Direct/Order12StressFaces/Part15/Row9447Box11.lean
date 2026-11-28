module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.box9447_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11.box9447_11_gram24

/-! # Gram checks for row 9447 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box9447_11_gram0 : Tree 12 := .split 12 0x403132604310b492403196b8a376a2548763b26343616031 7 8 (117282897398217) box9447_11_gram1 box9447_11_gram24
private theorem box9447_11_gram0_checked : box9447_11_gram0.checkToFrom row9447Orientation.signs (fun _ => false) box9447_11_start = true :=
  Tree.checkToFrom_split_eq box9447_11_gram0_run box9447_11_gram0_left_eq box9447_11_gram0_right_eq box9447_11_gram1_checked box9447_11_gram24_checked

def box9447_11 : CoherenceTree 12 := .box box9447_11_gram0

theorem box9447_11_checked : box9447_11.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9447Pattern) (s := row9447Orientation.signs) (cuts := row9447Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9447_11_gram0)
    box9447_11_start_eq box9447_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
