module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram308
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram329
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram332
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram372
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram381
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram392
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram401
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram457
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.box19941_28_gram488

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_28_gram36 : Tree 12 := .split 1 0x42b5 1 11 (40051258604355) box19941_28_gram37 box19941_28_gram52
private theorem box19941_28_gram36_checked : box19941_28_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram36_run box19941_28_gram36_left_eq box19941_28_gram36_right_eq box19941_28_gram37_checked box19941_28_gram52_checked

def box19941_28_gram16 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram17 box19941_28_gram36
private theorem box19941_28_gram16_checked : box19941_28_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram8_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram16_run box19941_28_gram16_left_eq box19941_28_gram16_right_eq box19941_28_gram17_checked box19941_28_gram36_checked

def box19941_28_gram8 : Tree 12 := .split 2 0xb251b051 3 11 (-141507325715166) box19941_28_gram9 box19941_28_gram16
private theorem box19941_28_gram8_checked : box19941_28_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram7_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram8_run box19941_28_gram8_left_eq box19941_28_gram8_right_eq box19941_28_gram9_checked box19941_28_gram16_checked

def box19941_28_gram60 : Tree 12 := .split 0 0x0 1 11 (62597051295646) box19941_28_gram61 box19941_28_gram82
private theorem box19941_28_gram60_checked : box19941_28_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram60_run box19941_28_gram60_left_eq box19941_28_gram60_right_eq box19941_28_gram61_checked box19941_28_gram82_checked

def box19941_28_gram97 : Tree 12 := .split 0 0x0 1 11 (62597051295646) box19941_28_gram98 box19941_28_gram111
private theorem box19941_28_gram97_checked : box19941_28_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram59_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram97_run box19941_28_gram97_left_eq box19941_28_gram97_right_eq box19941_28_gram98_checked box19941_28_gram111_checked

def box19941_28_gram59 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram60 box19941_28_gram97
private theorem box19941_28_gram59_checked : box19941_28_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram59_run box19941_28_gram59_left_eq box19941_28_gram59_right_eq box19941_28_gram60_checked box19941_28_gram97_checked

def box19941_28_gram57 : Tree 12 := .split 0 0x0 3 11 (-141507325715166) box19941_28_gram58 box19941_28_gram59
private theorem box19941_28_gram57_checked : box19941_28_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram57_run box19941_28_gram57_left_eq box19941_28_gram57_right_eq box19941_28_gram58_checked box19941_28_gram59_checked

def box19941_28_gram7 : Tree 12 := .split 0 0x0 1 11 (51324154950001) box19941_28_gram8 box19941_28_gram57
private theorem box19941_28_gram7_checked : box19941_28_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram7_run box19941_28_gram7_left_eq box19941_28_gram7_right_eq box19941_28_gram8_checked box19941_28_gram57_checked

def box19941_28_gram6 : Tree 12 := .split 0 0x0 4 11 (73869947641292) box19941_28_gram7 box19941_28_gram124
private theorem box19941_28_gram6_checked : box19941_28_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram6_run box19941_28_gram6_left_eq box19941_28_gram6_right_eq box19941_28_gram7_checked box19941_28_gram124_checked

def box19941_28_gram4 : Tree 12 := .split 0 0x0 3 11 (-164053118406457) box19941_28_gram5 box19941_28_gram6
private theorem box19941_28_gram4_checked : box19941_28_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram4_run box19941_28_gram4_left_eq box19941_28_gram4_right_eq box19941_28_gram5_checked box19941_28_gram6_checked

def box19941_28_gram149 : Tree 12 := .split 0 0x0 4 11 (73869947641292) box19941_28_gram150 box19941_28_gram173
private theorem box19941_28_gram149_checked : box19941_28_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram149_run box19941_28_gram149_left_eq box19941_28_gram149_right_eq box19941_28_gram150_checked box19941_28_gram173_checked

def box19941_28_gram3 : Tree 12 := .split 0 0x0 1 11 (73869947641292) box19941_28_gram4 box19941_28_gram149
private theorem box19941_28_gram3_checked : box19941_28_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram3_run box19941_28_gram3_left_eq box19941_28_gram3_right_eq box19941_28_gram4_checked box19941_28_gram149_checked

def box19941_28_gram2 : Tree 12 := .split 0 0x0 4 11 (118961533023874) box19941_28_gram3 box19941_28_gram184
private theorem box19941_28_gram2_checked : box19941_28_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram2_run box19941_28_gram2_left_eq box19941_28_gram2_right_eq box19941_28_gram3_checked box19941_28_gram184_checked

def box19941_28_gram204 : Tree 12 := .split 0 0x0 4 11 (73869947641292) box19941_28_gram205 box19941_28_gram234
private theorem box19941_28_gram204_checked : box19941_28_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram203_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram204_run box19941_28_gram204_left_eq box19941_28_gram204_right_eq box19941_28_gram205_checked box19941_28_gram234_checked

def box19941_28_gram288 : Tree 12 := .split 0 0x0 1 11 (85142843986937) box19941_28_gram289 box19941_28_gram308
private theorem box19941_28_gram288_checked : box19941_28_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram288_run box19941_28_gram288_left_eq box19941_28_gram288_right_eq box19941_28_gram289_checked box19941_28_gram308_checked

def box19941_28_gram274 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram275 box19941_28_gram288
private theorem box19941_28_gram274_checked : box19941_28_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram274_run box19941_28_gram274_left_eq box19941_28_gram274_right_eq box19941_28_gram275_checked box19941_28_gram288_checked

def box19941_28_gram273 : Tree 12 := .split 0 0x0 3 11 (-96415740332584) box19941_28_gram274 box19941_28_gram329
private theorem box19941_28_gram273_checked : box19941_28_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram273_run box19941_28_gram273_left_eq box19941_28_gram273_right_eq box19941_28_gram274_checked box19941_28_gram329_checked

def box19941_28_gram272 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram273 box19941_28_gram332
private theorem box19941_28_gram272_checked : box19941_28_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram272_run box19941_28_gram272_left_eq box19941_28_gram272_right_eq box19941_28_gram273_checked box19941_28_gram332_checked

def box19941_28_gram371 : Tree 12 := .split 2 0xb251b051 3 11 (-96415740332584) box19941_28_gram372 box19941_28_gram381
private theorem box19941_28_gram371_checked : box19941_28_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram347_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram371_run box19941_28_gram371_left_eq box19941_28_gram371_right_eq box19941_28_gram372_checked box19941_28_gram381_checked

def box19941_28_gram347 : Tree 12 := .split 0 0x0 1 11 (96415740332583) box19941_28_gram348 box19941_28_gram371
private theorem box19941_28_gram347_checked : box19941_28_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram271_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram347_run box19941_28_gram347_left_eq box19941_28_gram347_right_eq box19941_28_gram348_checked box19941_28_gram371_checked

def box19941_28_gram271 : Tree 12 := .split 0 0x0 4 11 (73869947641292) box19941_28_gram272 box19941_28_gram347
private theorem box19941_28_gram271_checked : box19941_28_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram203_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram271_run box19941_28_gram271_left_eq box19941_28_gram271_right_eq box19941_28_gram272_checked box19941_28_gram347_checked

def box19941_28_gram203 : Tree 12 := .split 0 0x0 1 11 (73869947641292) box19941_28_gram204 box19941_28_gram271
private theorem box19941_28_gram203_checked : box19941_28_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram202_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram203_run box19941_28_gram203_left_eq box19941_28_gram203_right_eq box19941_28_gram204_checked box19941_28_gram271_checked

def box19941_28_gram202 : Tree 12 := .split 0 0x0 3 11 (-73869947641293) box19941_28_gram203 box19941_28_gram392
private theorem box19941_28_gram202_checked : box19941_28_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram202_run box19941_28_gram202_left_eq box19941_28_gram202_right_eq box19941_28_gram203_checked box19941_28_gram392_checked

def box19941_28_gram201 : Tree 12 := .split 0 0x0 4 11 (118961533023874) box19941_28_gram202 box19941_28_gram401
private theorem box19941_28_gram201_checked : box19941_28_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram201_run box19941_28_gram201_left_eq box19941_28_gram201_right_eq box19941_28_gram202_checked box19941_28_gram401_checked

def box19941_28_gram1 : Tree 12 := .split 22 0x6320612060526032502121303210725361532153213032102153213032102153213032102153213032102153 3 11 (-118961533023875) box19941_28_gram2 box19941_28_gram201
private theorem box19941_28_gram1_checked : box19941_28_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram1_run box19941_28_gram1_left_eq box19941_28_gram1_right_eq box19941_28_gram2_checked box19941_28_gram201_checked

def box19941_28_gram456 : Tree 12 := .split 27 0x65712130612042103210725361532153605260325021213032102153213032102153213032102153213032102153b351b25121303210 4 11 (118961533023874) box19941_28_gram457 box19941_28_gram488
private theorem box19941_28_gram456_checked : box19941_28_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram456_run box19941_28_gram456_left_eq box19941_28_gram456_right_eq box19941_28_gram457_checked box19941_28_gram488_checked

def box19941_28_gram0 : Tree 12 := .split 17 0x21303210215321303210215321303210215321303210215343713251753121303210 1 11 (118961533023874) box19941_28_gram1 box19941_28_gram456
private theorem box19941_28_gram0_checked : box19941_28_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_start = true :=
  Tree.checkToFrom_split_eq box19941_28_gram0_run box19941_28_gram0_left_eq box19941_28_gram0_right_eq box19941_28_gram1_checked box19941_28_gram456_checked

def box19941_28 : CoherenceTree 12 := .box box19941_28_gram0

theorem box19941_28_checked : box19941_28.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (208959985835573, 209144703789039) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209144703789039)) (t := box19941_28_gram0)
    box19941_28_start_eq box19941_28_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
