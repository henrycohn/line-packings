module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.box12864_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12.box12864_12_gram4

/-! # Gram checks for row 12864 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12864_12_gram0 : Tree 12 := .split 14 0x2130321074a5ba752130321075baba754031213075ba85b743b7b173 4 6 (-117589355706549) box12864_12_gram1 box12864_12_gram4
private theorem box12864_12_gram0_checked : box12864_12_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_12_start = true :=
  Tree.checkToFrom_split_eq box12864_12_gram0_run box12864_12_gram0_left_eq box12864_12_gram0_right_eq box12864_12_gram1_checked box12864_12_gram4_checked

def box12864_12 : CoherenceTree 12 := .box box12864_12_gram0

theorem box12864_12_checked : box12864_12.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12864_12_gram0)
    box12864_12_start_eq box12864_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
