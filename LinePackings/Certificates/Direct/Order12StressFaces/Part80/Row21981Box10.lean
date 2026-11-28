module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.box21981_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.box21981_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.box21981_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.box21981_10_gram12

/-! # Gram checks for row 21981 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21981_10_gram10 : Tree 12 := .split 74 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b32153212130321021303210a2b5b1a5b283a132b251b32121303210a2b5b1a5ba85b2838532a132b251b32121303210b1a5ba85b2835432a1328571b251432121307120321021303210 0 7 (173449184163242) box21981_10_gram11 box21981_10_gram12
private theorem box21981_10_gram10_checked : box21981_10_gram10.checkToFrom row21981Orientation.signs (fun _ => false) box21981_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box21981_10_gram10_run box21981_10_gram10_left_eq box21981_10_gram10_right_eq box21981_10_gram11_checked box21981_10_gram12_checked

def box21981_10_gram2 : Tree 12 := .split 0 0x0 1 2 (88202709901412) box21981_10_gram3 box21981_10_gram10
private theorem box21981_10_gram2_checked : box21981_10_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_10_gram2_run box21981_10_gram2_left_eq box21981_10_gram2_right_eq box21981_10_gram3_checked box21981_10_gram10_checked

def box21981_10_gram0 : Tree 12 := .split 21 0x21303210215321303210215321303210215321303210215321303210738565a371532153946021303210 0 7 (137199510677045) box21981_10_gram1 box21981_10_gram2
private theorem box21981_10_gram0_checked : box21981_10_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_10_start = true :=
  Tree.checkToFrom_split_eq box21981_10_gram0_run box21981_10_gram0_left_eq box21981_10_gram0_right_eq box21981_10_gram1_checked box21981_10_gram2_checked

def box21981_10 : CoherenceTree 12 := .box box21981_10_gram0

theorem box21981_10_checked : box21981_10.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21981_10_gram0)
    box21981_10_start_eq box21981_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
