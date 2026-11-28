module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram248
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram262
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram267
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram283
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram298
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram307
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram335
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram344
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram351
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram390
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram410
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram427
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram444
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram445
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.box30328_19_gram456

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_19_gram10 : Tree 12 := .split 3 0xa1b572a5ba75 0 5 (92719166090920) box30328_19_gram11 box30328_19_gram30
private theorem box30328_19_gram10_checked : box30328_19_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram10_run box30328_19_gram10_left_eq box30328_19_gram10_right_eq box30328_19_gram11_checked box30328_19_gram30_checked

def box30328_19_gram9 : Tree 12 := .split 1 0x7230 5 7 (-164970399199245) box30328_19_gram10 box30328_19_gram51
private theorem box30328_19_gram9_checked : box30328_19_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram9_run box30328_19_gram9_left_eq box30328_19_gram9_right_eq box30328_19_gram10_checked box30328_19_gram51_checked

def box30328_19_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (69766550867536) box30328_19_gram6 box30328_19_gram9
private theorem box30328_19_gram5_checked : box30328_19_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram5_run box30328_19_gram5_left_eq box30328_19_gram5_right_eq box30328_19_gram6_checked box30328_19_gram9_checked

def box30328_19_gram3 : Tree 12 := .split 0 0x0 0 5 (69766550867536) box30328_19_gram4 box30328_19_gram5
private theorem box30328_19_gram3_checked : box30328_19_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram3_run box30328_19_gram3_left_eq box30328_19_gram3_right_eq box30328_19_gram4_checked box30328_19_gram5_checked

def box30328_19_gram2 : Tree 12 := .split 0 0x0 5 7 (-122458556190649) box30328_19_gram3 box30328_19_gram64
private theorem box30328_19_gram2_checked : box30328_19_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram2_run box30328_19_gram2_left_eq box30328_19_gram2_right_eq box30328_19_gram3_checked box30328_19_gram64_checked

def box30328_19_gram71 : Tree 12 := .split 0 0x0 5 7 (-164970399199245) box30328_19_gram72 box30328_19_gram91
private theorem box30328_19_gram71_checked : box30328_19_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram69_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram71_run box30328_19_gram71_left_eq box30328_19_gram71_right_eq box30328_19_gram72_checked box30328_19_gram91_checked

def box30328_19_gram69 : Tree 12 := .split 1 0x8073 0 5 (69766550867536) box30328_19_gram70 box30328_19_gram71
private theorem box30328_19_gram69_checked : box30328_19_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram68_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram69_run box30328_19_gram69_left_eq box30328_19_gram69_right_eq box30328_19_gram70_checked box30328_19_gram71_checked

def box30328_19_gram68 : Tree 12 := .split 2 0x72a6a672 0 7 (161577011761072) box30328_19_gram69 box30328_19_gram110
private theorem box30328_19_gram68_checked : box30328_19_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram67_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram68_run box30328_19_gram68_left_eq box30328_19_gram68_right_eq box30328_19_gram69_checked box30328_19_gram110_checked

def box30328_19_gram67 : Tree 12 := .split 10 0x72a6a67272a6a67272a6a67272a6a073a6727230 5 7 (-122458556190649) box30328_19_gram68 box30328_19_gram111
private theorem box30328_19_gram67_checked : box30328_19_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram67_run box30328_19_gram67_left_eq box30328_19_gram67_right_eq box30328_19_gram68_checked box30328_19_gram111_checked

def box30328_19_gram1 : Tree 12 := .split 2 0xb051a051 0 7 (115671781314304) box30328_19_gram2 box30328_19_gram67
private theorem box30328_19_gram1_checked : box30328_19_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram1_run box30328_19_gram1_left_eq box30328_19_gram1_right_eq box30328_19_gram2_checked box30328_19_gram67_checked

def box30328_19_gram143 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (92719166090920) box30328_19_gram144 box30328_19_gram157
private theorem box30328_19_gram143_checked : box30328_19_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram143_run box30328_19_gram143_left_eq box30328_19_gram143_right_eq box30328_19_gram144_checked box30328_19_gram157_checked

def box30328_19_gram142 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (138624396537688) box30328_19_gram143 box30328_19_gram180
private theorem box30328_19_gram142_checked : box30328_19_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram142_run box30328_19_gram142_left_eq box30328_19_gram142_right_eq box30328_19_gram143_checked box30328_19_gram180_checked

def box30328_19_gram141 : Tree 12 := .split 0 0x0 5 7 (-164970399199245) box30328_19_gram142 box30328_19_gram205
private theorem box30328_19_gram141_checked : box30328_19_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram141_run box30328_19_gram141_left_eq box30328_19_gram141_right_eq box30328_19_gram142_checked box30328_19_gram205_checked

def box30328_19_gram125 : Tree 12 := .split 0 0x0 0 7 (69766550867536) box30328_19_gram126 box30328_19_gram141
private theorem box30328_19_gram125_checked : box30328_19_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram125_run box30328_19_gram125_left_eq box30328_19_gram125_right_eq box30328_19_gram126_checked box30328_19_gram141_checked

def box30328_19_gram236 : Tree 12 := .split 5 0xa051a1b571b5b2a5ba75 0 5 (184529626984456) box30328_19_gram237 box30328_19_gram248
private theorem box30328_19_gram236_checked : box30328_19_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram236_run box30328_19_gram236_left_eq box30328_19_gram236_right_eq box30328_19_gram237_checked box30328_19_gram248_checked

def box30328_19_gram261 : Tree 12 := .split 0 0x0 0 5 (184529626984456) box30328_19_gram262 box30328_19_gram267
private theorem box30328_19_gram261_checked : box30328_19_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram261_run box30328_19_gram261_left_eq box30328_19_gram261_right_eq box30328_19_gram262_checked box30328_19_gram267_checked

def box30328_19_gram235 : Tree 12 := .split 0 0x0 5 7 (-164970399199245) box30328_19_gram236 box30328_19_gram261
private theorem box30328_19_gram235_checked : box30328_19_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram235_run box30328_19_gram235_left_eq box30328_19_gram235_right_eq box30328_19_gram236_checked box30328_19_gram261_checked

def box30328_19_gram297 : Tree 12 := .split 0 0x0 0 7 (92719166090920) box30328_19_gram298 box30328_19_gram307
private theorem box30328_19_gram297_checked : box30328_19_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram296_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram297_run box30328_19_gram297_left_eq box30328_19_gram297_right_eq box30328_19_gram298_checked box30328_19_gram307_checked

def box30328_19_gram327 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram328 box30328_19_gram335
private theorem box30328_19_gram327_checked : box30328_19_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram326_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram327_run box30328_19_gram327_left_eq box30328_19_gram327_right_eq box30328_19_gram328_checked box30328_19_gram335_checked

def box30328_19_gram326 : Tree 12 := .split 0 0x0 0 7 (92719166090920) box30328_19_gram327 box30328_19_gram344
private theorem box30328_19_gram326_checked : box30328_19_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram296_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram326_run box30328_19_gram326_left_eq box30328_19_gram326_right_eq box30328_19_gram327_checked box30328_19_gram344_checked

def box30328_19_gram296 : Tree 12 := .split 0 0x0 0 5 (184529626984456) box30328_19_gram297 box30328_19_gram326
private theorem box30328_19_gram296_checked : box30328_19_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram282_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram296_run box30328_19_gram296_left_eq box30328_19_gram296_right_eq box30328_19_gram297_checked box30328_19_gram326_checked

def box30328_19_gram282 : Tree 12 := .split 1 0xa073 5 7 (-164970399199245) box30328_19_gram283 box30328_19_gram296
private theorem box30328_19_gram282_checked : box30328_19_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram282_run box30328_19_gram282_left_eq box30328_19_gram282_right_eq box30328_19_gram283_checked box30328_19_gram296_checked

def box30328_19_gram234 : Tree 12 := .split 0 0x0 0 7 (69766550867536) box30328_19_gram235 box30328_19_gram282
private theorem box30328_19_gram234_checked : box30328_19_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram234_run box30328_19_gram234_left_eq box30328_19_gram234_right_eq box30328_19_gram235_checked box30328_19_gram282_checked

def box30328_19_gram124 : Tree 12 := .split 0 0x0 0 5 (161577011761072) box30328_19_gram125 box30328_19_gram234
private theorem box30328_19_gram124_checked : box30328_19_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram124_run box30328_19_gram124_left_eq box30328_19_gram124_right_eq box30328_19_gram125_checked box30328_19_gram234_checked

def box30328_19_gram123 : Tree 12 := .split 0 0x0 5 7 (-122458556190649) box30328_19_gram124 box30328_19_gram351
private theorem box30328_19_gram123_checked : box30328_19_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram122_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram123_run box30328_19_gram123_left_eq box30328_19_gram123_right_eq box30328_19_gram124_checked box30328_19_gram351_checked

def box30328_19_gram409 : Tree 12 := .split 1 0x65a7 0 5 (138624396537688) box30328_19_gram410 box30328_19_gram427
private theorem box30328_19_gram409_checked : box30328_19_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram389_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram409_run box30328_19_gram409_left_eq box30328_19_gram409_right_eq box30328_19_gram410_checked box30328_19_gram427_checked

def box30328_19_gram389 : Tree 12 := .split 1 0x8073 5 7 (-164970399199245) box30328_19_gram390 box30328_19_gram409
private theorem box30328_19_gram389_checked : box30328_19_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram388_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram389_run box30328_19_gram389_left_eq box30328_19_gram389_right_eq box30328_19_gram390_checked box30328_19_gram409_checked

def box30328_19_gram388 : Tree 12 := .split 0 0x0 0 7 (161577011761072) box30328_19_gram389 box30328_19_gram444
private theorem box30328_19_gram388_checked : box30328_19_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram387_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram388_run box30328_19_gram388_left_eq box30328_19_gram388_right_eq box30328_19_gram389_checked box30328_19_gram444_checked

def box30328_19_gram387 : Tree 12 := .split 0 0x0 0 5 (161577011761072) box30328_19_gram388 box30328_19_gram445
private theorem box30328_19_gram387_checked : box30328_19_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram386_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram387_run box30328_19_gram387_left_eq box30328_19_gram387_right_eq box30328_19_gram388_checked box30328_19_gram445_checked

def box30328_19_gram386 : Tree 12 := .split 16 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a073a6727230 5 7 (-122458556190649) box30328_19_gram387 box30328_19_gram456
private theorem box30328_19_gram386_checked : box30328_19_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram386_run box30328_19_gram386_left_eq box30328_19_gram386_right_eq box30328_19_gram387_checked box30328_19_gram456_checked

def box30328_19_gram122 : Tree 12 := .split 0 0x0 0 7 (115671781314304) box30328_19_gram123 box30328_19_gram386
private theorem box30328_19_gram122_checked : box30328_19_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram122_run box30328_19_gram122_left_eq box30328_19_gram122_right_eq box30328_19_gram123_checked box30328_19_gram386_checked

def box30328_19_gram0 : Tree 12 := .split 4 0x729692a665a26320 0 5 (115671781314304) box30328_19_gram1 box30328_19_gram122
private theorem box30328_19_gram0_checked : box30328_19_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_start = true :=
  Tree.checkToFrom_split_eq box30328_19_gram0_run box30328_19_gram0_left_eq box30328_19_gram0_right_eq box30328_19_gram1_checked box30328_19_gram122_checked

def box30328_19 : CoherenceTree 12 := .box box30328_19_gram0

theorem box30328_19_checked : box30328_19.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (207297524254374, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (207297524254374, 207482242207841)) (t := box30328_19_gram0)
    box30328_19_start_eq box30328_19_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
