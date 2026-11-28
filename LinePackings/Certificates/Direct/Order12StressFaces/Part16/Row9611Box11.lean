module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.box9611_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.box9611_11_gram22

/-! # Gram checks for row 9611 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box9611_11_gram0 : Tree 12 := .split 3 0x326096b84361 1 9 (121726370613165) box9611_11_gram1 box9611_11_gram22
private theorem box9611_11_gram0_checked : box9611_11_gram0.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_start = true :=
  Tree.checkToFrom_split_eq box9611_11_gram0_run box9611_11_gram0_left_eq box9611_11_gram0_right_eq box9611_11_gram1_checked box9611_11_gram22_checked

def box9611_11 : CoherenceTree 12 := .box box9611_11_gram0

theorem box9611_11_checked : box9611_11.withAngles row9611Pattern row9611Orientation.signs row9611Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9611Pattern) (s := row9611Orientation.signs) (cuts := row9611Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9611_11_gram0)
    box9611_11_start_eq box9611_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
