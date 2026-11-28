module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15.Bounds

/-! # Gram checks for row 8291 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8291_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram22_right.bind (run row8291Orientation.signs 9 0x723053208296907470439261324021404310))).map Grid.toRows)
private def box8291_15_gram36_run0 : Option (Grid 12) := box8291_15_gram36_run0Rows.map Grid.ofRows
private theorem box8291_15_gram36_run0_eq : (box8291_15_gram22_right.bind (run row8291Orientation.signs 9 0x723053208296907470439261324021404310)) = box8291_15_gram36_run0 := by decide +kernel

private theorem box8291_15_gram36_run : box8291_15_gram22_right.bind (run row8291Orientation.signs 9 0x723053208296907470439261324021404310) = box8291_15_gram36_run0 :=
  box8291_15_gram36_run0_eq

private def box8291_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram36_run0 0 0 0 6 (136711083994814) false).map Grid.toRows)
private def box8291_15_gram36_left : Option (Grid 12) := box8291_15_gram36_leftRows.map Grid.ofRows
private theorem box8291_15_gram36_left_eq : splitChild? row8291Orientation.signs box8291_15_gram36_run0 0 0 0 6 (136711083994814) false = box8291_15_gram36_left := by decide +kernel

private def box8291_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram36_run0 0 0 0 6 (136711083994814) true).map Grid.toRows)
private def box8291_15_gram36_right : Option (Grid 12) := box8291_15_gram36_rightRows.map Grid.ofRows
private theorem box8291_15_gram36_right_eq : splitChild? row8291Orientation.signs box8291_15_gram36_run0 0 0 0 6 (136711083994814) true = box8291_15_gram36_right := by decide +kernel

private def box8291_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram36_left.bind (run row8291Orientation.signs 1 0x8062))).map Grid.toRows)
private def box8291_15_gram37_run0 : Option (Grid 12) := box8291_15_gram37_run0Rows.map Grid.ofRows
private theorem box8291_15_gram37_run0_eq : (box8291_15_gram36_left.bind (run row8291Orientation.signs 1 0x8062)) = box8291_15_gram37_run0 := by decide +kernel

private theorem box8291_15_gram37_run : box8291_15_gram36_left.bind (run row8291Orientation.signs 1 0x8062) = box8291_15_gram37_run0 :=
  box8291_15_gram37_run0_eq

private def box8291_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram37_run0 0 0 0 4 (66386267550344) false).map Grid.toRows)
private def box8291_15_gram37_left : Option (Grid 12) := box8291_15_gram37_leftRows.map Grid.ofRows
private theorem box8291_15_gram37_left_eq : splitChild? row8291Orientation.signs box8291_15_gram37_run0 0 0 0 4 (66386267550344) false = box8291_15_gram37_left := by decide +kernel

private def box8291_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram37_run0 0 0 0 4 (66386267550344) true).map Grid.toRows)
private def box8291_15_gram37_right : Option (Grid 12) := box8291_15_gram37_rightRows.map Grid.ofRows
private theorem box8291_15_gram37_right_eq : splitChild? row8291Orientation.signs box8291_15_gram37_run0 0 0 0 4 (66386267550344) true = box8291_15_gram37_right := by decide +kernel

private def box8291_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram37_left.bind (run row8291Orientation.signs 10 0x908480628294a384704392618041834021404310))).map Grid.toRows)
private def box8291_15_gram38_run0 : Option (Grid 12) := box8291_15_gram38_run0Rows.map Grid.ofRows
private theorem box8291_15_gram38_run0_eq : (box8291_15_gram37_left.bind (run row8291Orientation.signs 10 0x908480628294a384704392618041834021404310)) = box8291_15_gram38_run0 := by decide +kernel

private theorem box8291_15_gram38_run : box8291_15_gram37_left.bind (run row8291Orientation.signs 10 0x908480628294a384704392618041834021404310) = box8291_15_gram38_run0 :=
  box8291_15_gram38_run0_eq

private def box8291_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram38_run0 0 0 0 6 (126027612790693) false).map Grid.toRows)
private def box8291_15_gram38_left : Option (Grid 12) := box8291_15_gram38_leftRows.map Grid.ofRows
private theorem box8291_15_gram38_left_eq : splitChild? row8291Orientation.signs box8291_15_gram38_run0 0 0 0 6 (126027612790693) false = box8291_15_gram38_left := by decide +kernel

private def box8291_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram38_run0 0 0 0 6 (126027612790693) true).map Grid.toRows)
private def box8291_15_gram38_right : Option (Grid 12) := box8291_15_gram38_rightRows.map Grid.ofRows
private theorem box8291_15_gram38_right_eq : splitChild? row8291Orientation.signs box8291_15_gram38_run0 0 0 0 6 (126027612790693) true = box8291_15_gram38_right := by decide +kernel

private def box8291_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram38_left.bind (run row8291Orientation.signs 32 0x20b5b2a5b0a55074b243704350a2ba5254a0b290ba80b980b48074607640754074b8b098b387b08780a6a28690a4b3845074a064704354a250a2a041769074808260874083403240a140b097a0968096a2869064))).map Grid.toRows)
private def box8291_15_gram39_run0 : Option (Grid 12) := box8291_15_gram39_run0Rows.map Grid.ofRows
private theorem box8291_15_gram39_run0_eq : (box8291_15_gram38_left.bind (run row8291Orientation.signs 32 0x20b5b2a5b0a55074b243704350a2ba5254a0b290ba80b980b48074607640754074b8b098b387b08780a6a28690a4b3845074a064704354a250a2a041769074808260874083403240a140b097a0968096a2869064)) = box8291_15_gram39_run0 := by decide +kernel

private def box8291_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram39_run0.bind (run row8291Orientation.signs 10 0x20b5b2a5b0a55074b243704350a2ba5254a0b290))).map Grid.toRows)
private def box8291_15_gram39_run32 : Option (Grid 12) := box8291_15_gram39_run32Rows.map Grid.ofRows
private theorem box8291_15_gram39_run32_eq : (box8291_15_gram39_run0.bind (run row8291Orientation.signs 10 0x20b5b2a5b0a55074b243704350a2ba5254a0b290)) = box8291_15_gram39_run32 := by decide +kernel

private theorem box8291_15_gram39_run : box8291_15_gram38_left.bind (run row8291Orientation.signs 42 0x20b5b2a5b0a55074b243704350a2ba5254a0b290ba80b980b48074607640754074b8b098b387b08780a6a28690a4b3845074a064704354a250a2a041769074808260874083403240a140b097a0968096a2869064) = box8291_15_gram39_run32 :=
  run_from_eq row8291Orientation.signs 32 10 0x20b5b2a5b0a55074b243704350a2ba5254a0b290ba80b980b48074607640754074b8b098b387b08780a6a28690a4b3845074a064704354a250a2a041769074808260874083403240a140b097a0968096a2869064 box8291_15_gram39_run0_eq (box8291_15_gram39_run32_eq)

def box8291_15_gram39 : Tree 12 := .close 42 0x20b5b2a5b0a55074b243704350a2ba5254a0b290ba80b980b48074607640754074b8b098b387b08780a6a28690a4b3845074a064704354a250a2a041769074808260874083403240a140b097a0968096a2869064
private theorem box8291_15_gram39_checked : box8291_15_gram39.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram39_run (by decide +kernel)

private def box8291_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram38_right.bind (run row8291Orientation.signs 24 0xb38787a9507454a2a792724042a58340a28682969261214042a5a286806282969261214042a5a28680a68296a0645062))).map Grid.toRows)
private def box8291_15_gram40_run0 : Option (Grid 12) := box8291_15_gram40_run0Rows.map Grid.ofRows
private theorem box8291_15_gram40_run0_eq : (box8291_15_gram38_right.bind (run row8291Orientation.signs 24 0xb38787a9507454a2a792724042a58340a28682969261214042a5a286806282969261214042a5a28680a68296a0645062)) = box8291_15_gram40_run0 := by decide +kernel

private theorem box8291_15_gram40_run : box8291_15_gram38_right.bind (run row8291Orientation.signs 24 0xb38787a9507454a2a792724042a58340a28682969261214042a5a286806282969261214042a5a28680a68296a0645062) = box8291_15_gram40_run0 :=
  box8291_15_gram40_run0_eq

private def box8291_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram40_run0 0 0 0 4 (60301284950887) false).map Grid.toRows)
private def box8291_15_gram40_left : Option (Grid 12) := box8291_15_gram40_leftRows.map Grid.ofRows
private theorem box8291_15_gram40_left_eq : splitChild? row8291Orientation.signs box8291_15_gram40_run0 0 0 0 4 (60301284950887) false = box8291_15_gram40_left := by decide +kernel

private def box8291_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram40_run0 0 0 0 4 (60301284950887) true).map Grid.toRows)
private def box8291_15_gram40_right : Option (Grid 12) := box8291_15_gram40_rightRows.map Grid.ofRows
private theorem box8291_15_gram40_right_eq : splitChild? row8291Orientation.signs box8291_15_gram40_run0 0 0 0 4 (60301284950887) true = box8291_15_gram40_right := by decide +kernel

private def box8291_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram40_left.bind (run row8291Orientation.signs 23 0x72b5b2a5b243ba80b480b387b08780a6a064b0528740b097b987a084908450748064b24372437043754032404310))).map Grid.toRows)
private def box8291_15_gram41_run0 : Option (Grid 12) := box8291_15_gram41_run0Rows.map Grid.ofRows
private theorem box8291_15_gram41_run0_eq : (box8291_15_gram40_left.bind (run row8291Orientation.signs 23 0x72b5b2a5b243ba80b480b387b08780a6a064b0528740b097b987a084908450748064b24372437043754032404310)) = box8291_15_gram41_run0 := by decide +kernel

private theorem box8291_15_gram41_run : box8291_15_gram40_left.bind (run row8291Orientation.signs 23 0x72b5b2a5b243ba80b480b387b08780a6a064b0528740b097b987a084908450748064b24372437043754032404310) = box8291_15_gram41_run0 :=
  box8291_15_gram41_run0_eq

def box8291_15_gram41 : Tree 12 := .close 23 0x72b5b2a5b243ba80b480b387b08780a6a064b0528740b097b987a084908450748064b24372437043754032404310
private theorem box8291_15_gram41_checked : box8291_15_gram41.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram41_run (by decide +kernel)

private def box8291_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram40_right.bind (run row8291Orientation.signs 32 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a55074b243b04354a250a2b052a780826075408340b097b38783a680a6a2868294a0945074a364a064b24370438062904292617540634053408240324021404310))).map Grid.toRows)
private def box8291_15_gram42_run0 : Option (Grid 12) := box8291_15_gram42_run0Rows.map Grid.ofRows
private theorem box8291_15_gram42_run0_eq : (box8291_15_gram40_right.bind (run row8291Orientation.signs 32 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a55074b243b04354a250a2b052a780826075408340b097b38783a680a6a2868294a0945074a364a064b24370438062904292617540634053408240324021404310)) = box8291_15_gram42_run0 := by decide +kernel

private def box8291_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram42_run0.bind (run row8291Orientation.signs 32 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a5))).map Grid.toRows)
private def box8291_15_gram42_run32 : Option (Grid 12) := box8291_15_gram42_run32Rows.map Grid.ofRows
private theorem box8291_15_gram42_run32_eq : (box8291_15_gram42_run0.bind (run row8291Orientation.signs 32 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a5)) = box8291_15_gram42_run32 := by decide +kernel

private theorem box8291_15_gram42_run : box8291_15_gram40_right.bind (run row8291Orientation.signs 64 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a55074b243b04354a250a2b052a780826075408340b097b38783a680a6a2868294a0945074a364a064b24370438062904292617540634053408240324021404310) = box8291_15_gram42_run32 :=
  run_from_eq row8291Orientation.signs 32 32 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a55074b243b04354a250a2b052a780826075408340b097b38783a680a6a2868294a0945074a364a064b24370438062904292617540634053408240324021404310 box8291_15_gram42_run0_eq (box8291_15_gram42_run32_eq)

def box8291_15_gram42 : Tree 12 := .close 64 0x40a5a085507485a354a37543704353a25062a3525432a340324074b865a885b753b7b387a28642a5a094b34290429261b480754082403240214087a9a28642a55074b243b04354a250a2b052a780826075408340b097b38783a680a6a2868294a0945074a364a064b24370438062904292617540634053408240324021404310
private theorem box8291_15_gram42_checked : box8291_15_gram42.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram42_run (by decide +kernel)

def box8291_15_gram40 : Tree 12 := .split 24 0xb38787a9507454a2a792724042a58340a28682969261214042a5a286806282969261214042a5a28680a68296a0645062 0 4 (60301284950887) box8291_15_gram41 box8291_15_gram42
private theorem box8291_15_gram40_checked : box8291_15_gram40.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram40_run box8291_15_gram40_left_eq box8291_15_gram40_right_eq box8291_15_gram41_checked box8291_15_gram42_checked

def box8291_15_gram38 : Tree 12 := .split 10 0x908480628294a384704392618041834021404310 0 6 (126027612790693) box8291_15_gram39 box8291_15_gram40
private theorem box8291_15_gram38_checked : box8291_15_gram38.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram38_run box8291_15_gram38_left_eq box8291_15_gram38_right_eq box8291_15_gram39_checked box8291_15_gram40_checked

private def box8291_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram37_right.bind (run row8291Orientation.signs 32 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a5829472439261324021408296a28642a58294a094904292612140a28642a5b0978296a286829492612140829642a592612140a28642a58296a2868294908470439261a041804121404310))).map Grid.toRows)
private def box8291_15_gram43_run0 : Option (Grid 12) := box8291_15_gram43_run0Rows.map Grid.ofRows
private theorem box8291_15_gram43_run0_eq : (box8291_15_gram37_right.bind (run row8291Orientation.signs 32 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a5829472439261324021408296a28642a58294a094904292612140a28642a5b0978296a286829492612140829642a592612140a28642a58296a2868294908470439261a041804121404310)) = box8291_15_gram43_run0 := by decide +kernel

private def box8291_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram43_run0.bind (run row8291Orientation.signs 32 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a582947243926132402140))).map Grid.toRows)
private def box8291_15_gram43_run32 : Option (Grid 12) := box8291_15_gram43_run32Rows.map Grid.ofRows
private theorem box8291_15_gram43_run32_eq : (box8291_15_gram43_run0.bind (run row8291Orientation.signs 32 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a582947243926132402140)) = box8291_15_gram43_run32 := by decide +kernel

private def box8291_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram43_run32.bind (run row8291Orientation.signs 32 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074))).map Grid.toRows)
private def box8291_15_gram43_run64 : Option (Grid 12) := box8291_15_gram43_run64Rows.map Grid.ofRows
private theorem box8291_15_gram43_run64_eq : (box8291_15_gram43_run32.bind (run row8291Orientation.signs 32 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074)) = box8291_15_gram43_run64 := by decide +kernel

private def box8291_15_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram43_run64.bind (run row8291Orientation.signs 31 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062))).map Grid.toRows)
private def box8291_15_gram43_run96 : Option (Grid 12) := box8291_15_gram43_run96Rows.map Grid.ofRows
private theorem box8291_15_gram43_run96_eq : (box8291_15_gram43_run64.bind (run row8291Orientation.signs 31 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062)) = box8291_15_gram43_run96 := by decide +kernel

private theorem box8291_15_gram43_run : box8291_15_gram37_right.bind (run row8291Orientation.signs 127 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a5829472439261324021408296a28642a58294a094904292612140a28642a5b0978296a286829492612140829642a592612140a28642a58296a2868294908470439261a041804121404310) = box8291_15_gram43_run96 :=
  run_from_eq row8291Orientation.signs 32 95 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a5829472439261324021408296a28642a58294a094904292612140a28642a5b0978296a286829492612140829642a592612140a28642a58296a2868294908470439261a041804121404310 box8291_15_gram43_run0_eq (run_from_eq row8291Orientation.signs 32 63 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a582947243926132402140 box8291_15_gram43_run32_eq (run_from_eq row8291Orientation.signs 32 31 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074 box8291_15_gram43_run64_eq (box8291_15_gram43_run96_eq)))

private def box8291_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram43_run96 0 0 0 6 (126027612790693) false).map Grid.toRows)
private def box8291_15_gram43_left : Option (Grid 12) := box8291_15_gram43_leftRows.map Grid.ofRows
private theorem box8291_15_gram43_left_eq : splitChild? row8291Orientation.signs box8291_15_gram43_run96 0 0 0 6 (126027612790693) false = box8291_15_gram43_left := by decide +kernel

private def box8291_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_15_gram43_run96 0 0 0 6 (126027612790693) true).map Grid.toRows)
private def box8291_15_gram43_right : Option (Grid 12) := box8291_15_gram43_rightRows.map Grid.ofRows
private theorem box8291_15_gram43_right_eq : splitChild? row8291Orientation.signs box8291_15_gram43_run96 0 0 0 6 (126027612790693) true = box8291_15_gram43_right := by decide +kernel

private def box8291_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram43_left.bind (run row8291Orientation.signs 32 0x407340727042427072b882b772b5b2a542a58294b2437243b342ba80b4807540b240324087a9b387b087a28642a58294a094507454a250a2a7928062b05290429261b48075402140))).map Grid.toRows)
private def box8291_15_gram44_run0 : Option (Grid 12) := box8291_15_gram44_run0Rows.map Grid.ofRows
private theorem box8291_15_gram44_run0_eq : (box8291_15_gram43_left.bind (run row8291Orientation.signs 32 0x407340727042427072b882b772b5b2a542a58294b2437243b342ba80b4807540b240324087a9b387b087a28642a58294a094507454a250a2a7928062b05290429261b48075402140)) = box8291_15_gram44_run0 := by decide +kernel

private def box8291_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram44_run0.bind (run row8291Orientation.signs 4 0x4073407270424270))).map Grid.toRows)
private def box8291_15_gram44_run32 : Option (Grid 12) := box8291_15_gram44_run32Rows.map Grid.ofRows
private theorem box8291_15_gram44_run32_eq : (box8291_15_gram44_run0.bind (run row8291Orientation.signs 4 0x4073407270424270)) = box8291_15_gram44_run32 := by decide +kernel

private theorem box8291_15_gram44_run : box8291_15_gram43_left.bind (run row8291Orientation.signs 36 0x407340727042427072b882b772b5b2a542a58294b2437243b342ba80b4807540b240324087a9b387b087a28642a58294a094507454a250a2a7928062b05290429261b48075402140) = box8291_15_gram44_run32 :=
  run_from_eq row8291Orientation.signs 32 4 0x407340727042427072b882b772b5b2a542a58294b2437243b342ba80b4807540b240324087a9b387b087a28642a58294a094507454a250a2a7928062b05290429261b48075402140 box8291_15_gram44_run0_eq (box8291_15_gram44_run32_eq)

def box8291_15_gram44 : Tree 12 := .close 36 0x407340727042427072b882b772b5b2a542a58294b2437243b342ba80b4807540b240324087a9b387b087a28642a58294a094507454a250a2a7928062b05290429261b48075402140
private theorem box8291_15_gram44_checked : box8291_15_gram44.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box8291_15_gram44_run (by decide +kernel)

private def box8291_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram43_right.bind (run row8291Orientation.signs 11 0xb2a5b243ba80b480b387b08780a6a086a0648062b052))).map Grid.toRows)
private def box8291_15_gram45_run0 : Option (Grid 12) := box8291_15_gram45_run0Rows.map Grid.ofRows
private theorem box8291_15_gram45_run0_eq : (box8291_15_gram43_right.bind (run row8291Orientation.signs 11 0xb2a5b243ba80b480b387b08780a6a086a0648062b052)) = box8291_15_gram45_run0 := by decide +kernel

private theorem box8291_15_gram45_run : box8291_15_gram43_right.bind (run row8291Orientation.signs 11 0xb2a5b243ba80b480b387b08780a6a086a0648062b052) = box8291_15_gram45_run0 :=
  box8291_15_gram45_run0_eq

def box8291_15_gram45 : Tree 12 := .close 11 0xb2a5b243ba80b480b387b08780a6a086a0648062b052
private theorem box8291_15_gram45_checked : box8291_15_gram45.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram45_run (by decide +kernel)

def box8291_15_gram43 : Tree 12 := .split 127 0x87a98296a28642a58294a0945074b2437243b04354a250a2a79290429261b480754032402140b3878296a28642a58294a09450747243b04354a250a28062b052904292613240214087a9b487b3878296a28642a58294a0945074b24354a250a2a7929042926175403240214087a9b487b3878296a28642a58294a0945074724354a250a2a79290429261754083403240214087a98296a28642a58294a094724354a250a2a79290429261324021408296a28642a5829472439261324021408296a28642a58294a094904292612140a28642a5b0978296a286829492612140829642a592612140a28642a58296a2868294908470439261a041804121404310 0 6 (126027612790693) box8291_15_gram44 box8291_15_gram45
private theorem box8291_15_gram43_checked : box8291_15_gram43.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram43_run box8291_15_gram43_left_eq box8291_15_gram43_right_eq box8291_15_gram44_checked box8291_15_gram45_checked

def box8291_15_gram37 : Tree 12 := .split 1 0x8062 0 4 (66386267550344) box8291_15_gram38 box8291_15_gram43
private theorem box8291_15_gram37_checked : box8291_15_gram37.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box8291_15_gram37_run box8291_15_gram37_left_eq box8291_15_gram37_right_eq box8291_15_gram38_checked box8291_15_gram43_checked

private def box8291_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram36_right.bind (run row8291Orientation.signs 32 0x90855062859065a995a865a885b785a087909580754085b7a08695a4507454a250a2806287907540a286a08642a5829454a250a28062a28642a5829450428290a2869286a08642a58290a286928690848062829080a690a4a06490628062))).map Grid.toRows)
private def box8291_15_gram46_run0 : Option (Grid 12) := box8291_15_gram46_run0Rows.map Grid.ofRows
private theorem box8291_15_gram46_run0_eq : (box8291_15_gram36_right.bind (run row8291Orientation.signs 32 0x90855062859065a995a865a885b785a087909580754085b7a08695a4507454a250a2806287907540a286a08642a5829454a250a28062a28642a5829450428290a2869286a08642a58290a286928690848062829080a690a4a06490628062)) = box8291_15_gram46_run0 := by decide +kernel

private def box8291_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_15_gram46_run0.bind (run row8291Orientation.signs 15 0x90855062859065a995a865a885b785a087909580754085b7a08695a45074))).map Grid.toRows)
private def box8291_15_gram46_run32 : Option (Grid 12) := box8291_15_gram46_run32Rows.map Grid.ofRows
private theorem box8291_15_gram46_run32_eq : (box8291_15_gram46_run0.bind (run row8291Orientation.signs 15 0x90855062859065a995a865a885b785a087909580754085b7a08695a45074)) = box8291_15_gram46_run32 := by decide +kernel

private theorem box8291_15_gram46_run : box8291_15_gram36_right.bind (run row8291Orientation.signs 47 0x90855062859065a995a865a885b785a087909580754085b7a08695a4507454a250a2806287907540a286a08642a5829454a250a28062a28642a5829450428290a2869286a08642a58290a286928690848062829080a690a4a06490628062) = box8291_15_gram46_run32 :=
  run_from_eq row8291Orientation.signs 32 15 0x90855062859065a995a865a885b785a087909580754085b7a08695a4507454a250a2806287907540a286a08642a5829454a250a28062a28642a5829450428290a2869286a08642a58290a286928690848062829080a690a4a06490628062 box8291_15_gram46_run0_eq (box8291_15_gram46_run32_eq)

def box8291_15_gram46 : Tree 12 := .close 47 0x90855062859065a995a865a885b785a087909580754085b7a08695a4507454a250a2806287907540a286a08642a5829454a250a28062a28642a5829450428290a2869286a08642a58290a286928690848062829080a690a4a06490628062
private theorem box8291_15_gram46_checked : box8291_15_gram46.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box8291_15_gram46_run (by decide +kernel)

def box8291_15_gram36 : Tree 12 := .split 9 0x723053208296907470439261324021404310 0 6 (136711083994814) box8291_15_gram37 box8291_15_gram46
theorem box8291_15_gram36_checked : box8291_15_gram36.checkToFrom row8291Orientation.signs (fun _ => false) box8291_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box8291_15_gram36_run box8291_15_gram36_left_eq box8291_15_gram36_right_eq box8291_15_gram37_checked box8291_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
