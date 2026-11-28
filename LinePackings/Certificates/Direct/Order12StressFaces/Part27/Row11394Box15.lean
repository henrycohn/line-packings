module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.box11394_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15.box11394_15_gram6

/-! # Gram checks for row 11394 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11394_15_gram0 : Tree 12 := .split 18 0x4031b4a9a4b9b4a9a2b6b2768143b0724381a4b9b4a9b384a384a18491848143b372a372 5 11 (-98260165659244) box11394_15_gram1 box11394_15_gram6
private theorem box11394_15_gram0_checked : box11394_15_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_15_start = true :=
  Tree.checkToFrom_split_eq box11394_15_gram0_run box11394_15_gram0_left_eq box11394_15_gram0_right_eq box11394_15_gram1_checked box11394_15_gram6_checked

def box11394_15 : CoherenceTree 12 := .box box11394_15_gram0

theorem box11394_15_checked : box11394_15.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11394_15_gram0)
    box11394_15_start_eq box11394_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
