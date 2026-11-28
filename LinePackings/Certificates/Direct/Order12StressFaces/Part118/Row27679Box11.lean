module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram254
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram257
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.box27679_11_gram268

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_11_gram15 : Tree 12 := .split 0 0x0 1 7 (-61815291021351) box27679_11_gram16 box27679_11_gram37
private theorem box27679_11_gram15_checked : box27679_11_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram15_run box27679_11_gram15_left_eq box27679_11_gram15_right_eq box27679_11_gram16_checked box27679_11_gram37_checked

def box27679_11_gram1 : Tree 12 := .split 4 0x4395549364315431 1 7 (-98134611637603) box27679_11_gram2 box27679_11_gram15
private theorem box27679_11_gram1_checked : box27679_11_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram1_run box27679_11_gram1_left_eq box27679_11_gram1_right_eq box27679_11_gram2_checked box27679_11_gram15_checked

def box27679_11_gram96 : Tree 12 := .split 1 0xb384 1 7 (-107214441791666) box27679_11_gram97 box27679_11_gram104
private theorem box27679_11_gram96_checked : box27679_11_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram96_run box27679_11_gram96_left_eq box27679_11_gram96_right_eq box27679_11_gram97_checked box27679_11_gram104_checked

def box27679_11_gram82 : Tree 12 := .split 0 0x0 3 4 (156003550849997) box27679_11_gram83 box27679_11_gram96
private theorem box27679_11_gram82_checked : box27679_11_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram82_run box27679_11_gram82_left_eq box27679_11_gram82_right_eq box27679_11_gram83_checked box27679_11_gram96_checked

def box27679_11_gram72 : Tree 12 := .split 1 0xb384 1 7 (-116294271945729) box27679_11_gram73 box27679_11_gram82
private theorem box27679_11_gram72_checked : box27679_11_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram72_run box27679_11_gram72_left_eq box27679_11_gram72_right_eq box27679_11_gram73_checked box27679_11_gram82_checked

def box27679_11_gram56 : Tree 12 := .split 0 0x0 3 4 (146282445687559) box27679_11_gram57 box27679_11_gram72
private theorem box27679_11_gram56_checked : box27679_11_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram56_run box27679_11_gram56_left_eq box27679_11_gram56_right_eq box27679_11_gram57_checked box27679_11_gram72_checked

def box27679_11_gram54 : Tree 12 := .split 2 0x91434031 1 7 (-134453932253855) box27679_11_gram55 box27679_11_gram56
private theorem box27679_11_gram54_checked : box27679_11_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram54_run box27679_11_gram54_left_eq box27679_11_gram54_right_eq box27679_11_gram55_checked box27679_11_gram56_checked

def box27679_11_gram53 : Tree 12 := .split 1 0x8271 3 4 (165724656012436) box27679_11_gram54 box27679_11_gram111
private theorem box27679_11_gram53_checked : box27679_11_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram53_run box27679_11_gram53_left_eq box27679_11_gram53_right_eq box27679_11_gram54_checked box27679_11_gram111_checked

def box27679_11_gram134 : Tree 12 := .split 3 0xb38491437341 1 7 (-89054781483540) box27679_11_gram135 box27679_11_gram142
private theorem box27679_11_gram134_checked : box27679_11_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram124_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram134_run box27679_11_gram134_left_eq box27679_11_gram134_right_eq box27679_11_gram135_checked box27679_11_gram142_checked

def box27679_11_gram124 : Tree 12 := .split 0 0x0 3 4 (136561340525120) box27679_11_gram125 box27679_11_gram134
private theorem box27679_11_gram124_checked : box27679_11_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram124_run box27679_11_gram124_left_eq box27679_11_gram124_right_eq box27679_11_gram125_checked box27679_11_gram134_checked

def box27679_11_gram149 : Tree 12 := .split 3 0xa8b7b781b741 3 4 (136561340525120) box27679_11_gram150 box27679_11_gram159
private theorem box27679_11_gram149_checked : box27679_11_gram149.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram123_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram149_run box27679_11_gram149_left_eq box27679_11_gram149_right_eq box27679_11_gram150_checked box27679_11_gram159_checked

def box27679_11_gram123 : Tree 12 := .split 4 0xb193914364315431 1 7 (-79974951329477) box27679_11_gram124 box27679_11_gram149
private theorem box27679_11_gram123_checked : box27679_11_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram122_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram123_run box27679_11_gram123_left_eq box27679_11_gram123_right_eq box27679_11_gram124_checked box27679_11_gram149_checked

def box27679_11_gram175 : Tree 12 := .split 0 0x0 3 4 (156003550849997) box27679_11_gram176 box27679_11_gram191
private theorem box27679_11_gram175_checked : box27679_11_gram175.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram174_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram175_run box27679_11_gram175_left_eq box27679_11_gram175_right_eq box27679_11_gram176_checked box27679_11_gram191_checked

def box27679_11_gram174 : Tree 12 := .split 3 0xb384b1939143 1 7 (-79974951329477) box27679_11_gram175 box27679_11_gram206
private theorem box27679_11_gram174_checked : box27679_11_gram174.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram122_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram174_run box27679_11_gram174_left_eq box27679_11_gram174_right_eq box27679_11_gram175_checked box27679_11_gram206_checked

def box27679_11_gram122 : Tree 12 := .split 0 0x0 3 4 (146282445687559) box27679_11_gram123 box27679_11_gram174
private theorem box27679_11_gram122_checked : box27679_11_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram121_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram122_run box27679_11_gram122_left_eq box27679_11_gram122_right_eq box27679_11_gram123_checked box27679_11_gram174_checked

def box27679_11_gram236 : Tree 12 := .split 3 0x914390434031 1 7 (-43655630713225) box27679_11_gram237 box27679_11_gram254
private theorem box27679_11_gram236_checked : box27679_11_gram236.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram235_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram236_run box27679_11_gram236_left_eq box27679_11_gram236_right_eq box27679_11_gram237_checked box27679_11_gram254_checked

def box27679_11_gram235 : Tree 12 := .split 4 0xa187a8b7b781b741 3 4 (146282445687559) box27679_11_gram236 box27679_11_gram257
private theorem box27679_11_gram235_checked : box27679_11_gram235.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram121_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram235_run box27679_11_gram235_left_eq box27679_11_gram235_right_eq box27679_11_gram236_checked box27679_11_gram257_checked

def box27679_11_gram121 : Tree 12 := .split 5 0xb1939140b08391434031 1 7 (-61815291021351) box27679_11_gram122 box27679_11_gram235
private theorem box27679_11_gram121_checked : box27679_11_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram121_run box27679_11_gram121_left_eq box27679_11_gram121_right_eq box27679_11_gram122_checked box27679_11_gram235_checked

def box27679_11_gram120 : Tree 12 := .split 0 0x0 3 4 (165724656012436) box27679_11_gram121 box27679_11_gram268
private theorem box27679_11_gram120_checked : box27679_11_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram120_run box27679_11_gram120_left_eq box27679_11_gram120_right_eq box27679_11_gram121_checked box27679_11_gram268_checked

def box27679_11_gram52 : Tree 12 := .split 1 0xb384 1 7 (-98134611637603) box27679_11_gram53 box27679_11_gram120
private theorem box27679_11_gram52_checked : box27679_11_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram52_run box27679_11_gram52_left_eq box27679_11_gram52_right_eq box27679_11_gram53_checked box27679_11_gram120_checked

def box27679_11_gram0 : Tree 12 := .split 10 0x2130321021303210b18475637163853121303210 3 4 (126840235362682) box27679_11_gram1 box27679_11_gram52
private theorem box27679_11_gram0_checked : box27679_11_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_start = true :=
  Tree.checkToFrom_split_eq box27679_11_gram0_run box27679_11_gram0_left_eq box27679_11_gram0_right_eq box27679_11_gram1_checked box27679_11_gram52_checked

def box27679_11 : CoherenceTree 12 := .box box27679_11_gram0

theorem box27679_11_checked : box27679_11.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27679_11_gram0)
    box27679_11_start_eq box27679_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
