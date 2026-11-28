module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.box21109_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.box21109_8_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.box21109_8_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.box21109_8_gram24

/-! # Gram checks for row 21109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_8_gram3 : Tree 12 := .split 27 0x5321a253215380436052541032107385b184a0549054845321536543a432423153215021541032102153532150213210215332515321 0 7 (175665125591393) box21109_8_gram4 box21109_8_gram13
private theorem box21109_8_gram3_checked : box21109_8_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram3_run box21109_8_gram3_left_eq box21109_8_gram3_right_eq box21109_8_gram4_checked box21109_8_gram13_checked

def box21109_8_gram2 : Tree 12 := .split 0 0x0 1 2 (85062988361073) box21109_8_gram3 box21109_8_gram24
private theorem box21109_8_gram2_checked : box21109_8_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram2_run box21109_8_gram2_left_eq box21109_8_gram2_right_eq box21109_8_gram3_checked box21109_8_gram24_checked

def box21109_8_gram0 : Tree 12 := .split 35 0x21538043548184535481213032108453213054103210b08321535432502121303210b37521538051502121303210748573859875847521539043634032406140213063103210 0 7 (143109137161080) box21109_8_gram1 box21109_8_gram2
private theorem box21109_8_gram0_checked : box21109_8_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_start = true :=
  Tree.checkToFrom_split_eq box21109_8_gram0_run box21109_8_gram0_left_eq box21109_8_gram0_right_eq box21109_8_gram1_checked box21109_8_gram2_checked

def box21109_8 : CoherenceTree 12 := .box box21109_8_gram0

theorem box21109_8_checked : box21109_8.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21109_8_gram0)
    box21109_8_start_eq box21109_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
