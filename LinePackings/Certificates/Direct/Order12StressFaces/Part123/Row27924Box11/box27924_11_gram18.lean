module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

/-! # Gram checks for row 27924 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram17_left.bind (run row27924Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27924_11_gram18_run0 : Option (Grid 12) := box27924_11_gram18_run0Rows.map Grid.ofRows
private theorem box27924_11_gram18_run0_eq : (box27924_11_gram17_left.bind (run row27924Orientation.signs 2 0x54718271)) = box27924_11_gram18_run0 := by decide +kernel

private theorem box27924_11_gram18_run : box27924_11_gram17_left.bind (run row27924Orientation.signs 2 0x54718271) = box27924_11_gram18_run0 :=
  box27924_11_gram18_run0_eq

private def box27924_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram18_run0 0 0 3 7 (44307553341106) false).map Grid.toRows)
private def box27924_11_gram18_left : Option (Grid 12) := box27924_11_gram18_leftRows.map Grid.ofRows
private theorem box27924_11_gram18_left_eq : splitChild? row27924Orientation.signs box27924_11_gram18_run0 0 0 3 7 (44307553341106) false = box27924_11_gram18_left := by decide +kernel

private def box27924_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram18_run0 0 0 3 7 (44307553341106) true).map Grid.toRows)
private def box27924_11_gram18_right : Option (Grid 12) := box27924_11_gram18_rightRows.map Grid.ofRows
private theorem box27924_11_gram18_right_eq : splitChild? row27924Orientation.signs box27924_11_gram18_run0 0 0 3 7 (44307553341106) true = box27924_11_gram18_right := by decide +kernel

private def box27924_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram18_left.bind (run row27924Orientation.signs 9 0x915353419230957343713270437597837031))).map Grid.toRows)
private def box27924_11_gram19_run0 : Option (Grid 12) := box27924_11_gram19_run0Rows.map Grid.ofRows
private theorem box27924_11_gram19_run0_eq : (box27924_11_gram18_left.bind (run row27924Orientation.signs 9 0x915353419230957343713270437597837031)) = box27924_11_gram19_run0 := by decide +kernel

private theorem box27924_11_gram19_run : box27924_11_gram18_left.bind (run row27924Orientation.signs 9 0x915353419230957343713270437597837031) = box27924_11_gram19_run0 :=
  box27924_11_gram19_run0_eq

private def box27924_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram19_run0 0 0 1 7 (-102112764181131) false).map Grid.toRows)
private def box27924_11_gram19_left : Option (Grid 12) := box27924_11_gram19_leftRows.map Grid.ofRows
private theorem box27924_11_gram19_left_eq : splitChild? row27924Orientation.signs box27924_11_gram19_run0 0 0 1 7 (-102112764181131) false = box27924_11_gram19_left := by decide +kernel

private def box27924_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram19_run0 0 0 1 7 (-102112764181131) true).map Grid.toRows)
private def box27924_11_gram19_right : Option (Grid 12) := box27924_11_gram19_rightRows.map Grid.ofRows
private theorem box27924_11_gram19_right_eq : splitChild? row27924Orientation.signs box27924_11_gram19_run0 0 0 1 7 (-102112764181131) true = box27924_11_gram19_right := by decide +kernel

private def box27924_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram19_left.bind (run row27924Orientation.signs 7 0xb451b175b7535341547143717031))).map Grid.toRows)
private def box27924_11_gram20_run0 : Option (Grid 12) := box27924_11_gram20_run0Rows.map Grid.ofRows
private theorem box27924_11_gram20_run0_eq : (box27924_11_gram19_left.bind (run row27924Orientation.signs 7 0xb451b175b7535341547143717031)) = box27924_11_gram20_run0 := by decide +kernel

private theorem box27924_11_gram20_run : box27924_11_gram19_left.bind (run row27924Orientation.signs 7 0xb451b175b7535341547143717031) = box27924_11_gram20_run0 :=
  box27924_11_gram20_run0_eq

private def box27924_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram20_run0 0 0 3 7 (34901761873102) false).map Grid.toRows)
private def box27924_11_gram20_left : Option (Grid 12) := box27924_11_gram20_leftRows.map Grid.ofRows
private theorem box27924_11_gram20_left_eq : splitChild? row27924Orientation.signs box27924_11_gram20_run0 0 0 3 7 (34901761873102) false = box27924_11_gram20_left := by decide +kernel

private def box27924_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram20_run0 0 0 3 7 (34901761873102) true).map Grid.toRows)
private def box27924_11_gram20_right : Option (Grid 12) := box27924_11_gram20_rightRows.map Grid.ofRows
private theorem box27924_11_gram20_right_eq : splitChild? row27924Orientation.signs box27924_11_gram20_run0 0 0 3 7 (34901761873102) true = box27924_11_gram20_right := by decide +kernel

private def box27924_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram20_left.bind (run row27924Orientation.signs 31 0x521021a9a2b6ba84a174a793b873b27392739173b753a352b451a5413270b397a2b6b475b175ba84a1849783b8738473b27352735073b753437170313270))).map Grid.toRows)
private def box27924_11_gram21_run0 : Option (Grid 12) := box27924_11_gram21_run0Rows.map Grid.ofRows
private theorem box27924_11_gram21_run0_eq : (box27924_11_gram20_left.bind (run row27924Orientation.signs 31 0x521021a9a2b6ba84a174a793b873b27392739173b753a352b451a5413270b397a2b6b475b175ba84a1849783b8738473b27352735073b753437170313270)) = box27924_11_gram21_run0 := by decide +kernel

private theorem box27924_11_gram21_run : box27924_11_gram20_left.bind (run row27924Orientation.signs 31 0x521021a9a2b6ba84a174a793b873b27392739173b753a352b451a5413270b397a2b6b475b175ba84a1849783b8738473b27352735073b753437170313270) = box27924_11_gram21_run0 :=
  box27924_11_gram21_run0_eq

def box27924_11_gram21 : Tree 12 := .close 31 0x521021a9a2b6ba84a174a793b873b27392739173b753a352b451a5413270b397a2b6b475b175ba84a1849783b8738473b27352735073b753437170313270
private theorem box27924_11_gram21_checked : box27924_11_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram21_run (by decide +kernel)

private def box27924_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram20_right.bind (run row27924Orientation.signs 25 0xb2a6ba84b873b273b753b453a2918471534192703270b897b397a18497839083927391738173217380734371327170313270))).map Grid.toRows)
private def box27924_11_gram22_run0 : Option (Grid 12) := box27924_11_gram22_run0Rows.map Grid.ofRows
private theorem box27924_11_gram22_run0_eq : (box27924_11_gram20_right.bind (run row27924Orientation.signs 25 0xb2a6ba84b873b273b753b453a2918471534192703270b897b397a18497839083927391738173217380734371327170313270)) = box27924_11_gram22_run0 := by decide +kernel

private theorem box27924_11_gram22_run : box27924_11_gram20_right.bind (run row27924Orientation.signs 25 0xb2a6ba84b873b273b753b453a2918471534192703270b897b397a18497839083927391738173217380734371327170313270) = box27924_11_gram22_run0 :=
  box27924_11_gram22_run0_eq

def box27924_11_gram22 : Tree 12 := .close 25 0xb2a6ba84b873b273b753b453a2918471534192703270b897b397a18497839083927391738173217380734371327170313270
private theorem box27924_11_gram22_checked : box27924_11_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram22_run (by decide +kernel)

def box27924_11_gram20 : Tree 12 := .split 7 0xb451b175b7535341547143717031 3 7 (34901761873102) box27924_11_gram21 box27924_11_gram22
private theorem box27924_11_gram20_checked : box27924_11_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram20_run box27924_11_gram20_left_eq box27924_11_gram20_right_eq box27924_11_gram21_checked box27924_11_gram22_checked

private def box27924_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27924_11_gram23_run0 : Option (Grid 12) := box27924_11_gram23_run0Rows.map Grid.ofRows
private theorem box27924_11_gram23_run0_eq : (box27924_11_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371)) = box27924_11_gram23_run0 := by decide +kernel

private theorem box27924_11_gram23_run : box27924_11_gram19_right.bind (run row27924Orientation.signs 3 0x534154714371) = box27924_11_gram23_run0 :=
  box27924_11_gram23_run0_eq

private def box27924_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram23_run0 0 0 3 7 (34901761873102) false).map Grid.toRows)
private def box27924_11_gram23_left : Option (Grid 12) := box27924_11_gram23_leftRows.map Grid.ofRows
private theorem box27924_11_gram23_left_eq : splitChild? row27924Orientation.signs box27924_11_gram23_run0 0 0 3 7 (34901761873102) false = box27924_11_gram23_left := by decide +kernel

private def box27924_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram23_run0 0 0 3 7 (34901761873102) true).map Grid.toRows)
private def box27924_11_gram23_right : Option (Grid 12) := box27924_11_gram23_rightRows.map Grid.ofRows
private theorem box27924_11_gram23_right_eq : splitChild? row27924Orientation.signs box27924_11_gram23_run0 0 0 3 7 (34901761873102) true = box27924_11_gram23_right := by decide +kernel

private def box27924_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram23_left.bind (run row27924Orientation.signs 22 0x7321321021a9a2b6ba84b873b273927391732173b753b4513270b397b475b175a18497838473b75343717031))).map Grid.toRows)
private def box27924_11_gram24_run0 : Option (Grid 12) := box27924_11_gram24_run0Rows.map Grid.ofRows
private theorem box27924_11_gram24_run0_eq : (box27924_11_gram23_left.bind (run row27924Orientation.signs 22 0x7321321021a9a2b6ba84b873b273927391732173b753b4513270b397b475b175a18497838473b75343717031)) = box27924_11_gram24_run0 := by decide +kernel

private theorem box27924_11_gram24_run : box27924_11_gram23_left.bind (run row27924Orientation.signs 22 0x7321321021a9a2b6ba84b873b273927391732173b753b4513270b397b475b175a18497838473b75343717031) = box27924_11_gram24_run0 :=
  box27924_11_gram24_run0_eq

def box27924_11_gram24 : Tree 12 := .close 22 0x7321321021a9a2b6ba84b873b273927391732173b753b4513270b397b475b175a18497838473b75343717031
private theorem box27924_11_gram24_checked : box27924_11_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram24_run (by decide +kernel)

private def box27924_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram23_right.bind (run row27924Orientation.signs 18 0x21a8a2b6ba84a184b873b27382732173b753b45384713270b397b47597838173b7537031))).map Grid.toRows)
private def box27924_11_gram25_run0 : Option (Grid 12) := box27924_11_gram25_run0Rows.map Grid.ofRows
private theorem box27924_11_gram25_run0_eq : (box27924_11_gram23_right.bind (run row27924Orientation.signs 18 0x21a8a2b6ba84a184b873b27382732173b753b45384713270b397b47597838173b7537031)) = box27924_11_gram25_run0 := by decide +kernel

private theorem box27924_11_gram25_run : box27924_11_gram23_right.bind (run row27924Orientation.signs 18 0x21a8a2b6ba84a184b873b27382732173b753b45384713270b397b47597838173b7537031) = box27924_11_gram25_run0 :=
  box27924_11_gram25_run0_eq

def box27924_11_gram25 : Tree 12 := .close 18 0x21a8a2b6ba84a184b873b27382732173b753b45384713270b397b47597838173b7537031
private theorem box27924_11_gram25_checked : box27924_11_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram25_run (by decide +kernel)

def box27924_11_gram23 : Tree 12 := .split 3 0x534154714371 3 7 (34901761873102) box27924_11_gram24 box27924_11_gram25
private theorem box27924_11_gram23_checked : box27924_11_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram23_run box27924_11_gram23_left_eq box27924_11_gram23_right_eq box27924_11_gram24_checked box27924_11_gram25_checked

def box27924_11_gram19 : Tree 12 := .split 9 0x915353419230957343713270437597837031 1 7 (-102112764181131) box27924_11_gram20 box27924_11_gram23
private theorem box27924_11_gram19_checked : box27924_11_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram19_run box27924_11_gram19_left_eq box27924_11_gram19_right_eq box27924_11_gram20_checked box27924_11_gram23_checked

private def box27924_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram18_right.bind (run row27924Orientation.signs 16 0x8597957321735341a04140313210217390734371b89743759175978353717031))).map Grid.toRows)
private def box27924_11_gram26_run0 : Option (Grid 12) := box27924_11_gram26_run0Rows.map Grid.ofRows
private theorem box27924_11_gram26_run0_eq : (box27924_11_gram18_right.bind (run row27924Orientation.signs 16 0x8597957321735341a04140313210217390734371b89743759175978353717031)) = box27924_11_gram26_run0 := by decide +kernel

private theorem box27924_11_gram26_run : box27924_11_gram18_right.bind (run row27924Orientation.signs 16 0x8597957321735341a04140313210217390734371b89743759175978353717031) = box27924_11_gram26_run0 :=
  box27924_11_gram26_run0_eq

private def box27924_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram26_run0 0 0 1 7 (-102112764181131) false).map Grid.toRows)
private def box27924_11_gram26_left : Option (Grid 12) := box27924_11_gram26_leftRows.map Grid.ofRows
private theorem box27924_11_gram26_left_eq : splitChild? row27924Orientation.signs box27924_11_gram26_run0 0 0 1 7 (-102112764181131) false = box27924_11_gram26_left := by decide +kernel

private def box27924_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram26_run0 0 0 1 7 (-102112764181131) true).map Grid.toRows)
private def box27924_11_gram26_right : Option (Grid 12) := box27924_11_gram26_rightRows.map Grid.ofRows
private theorem box27924_11_gram26_right_eq : splitChild? row27924Orientation.signs box27924_11_gram26_run0 0 0 1 7 (-102112764181131) true = box27924_11_gram26_right := by decide +kernel

private def box27924_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram26_left.bind (run row27924Orientation.signs 32 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a1848273b753b253605221303210b39752878175a084857382735073b7535341403121303210b3979173217390738073b75385715471437182713271703192303210))).map Grid.toRows)
private def box27924_11_gram27_run0 : Option (Grid 12) := box27924_11_gram27_run0Rows.map Grid.ofRows
private theorem box27924_11_gram27_run0_eq : (box27924_11_gram26_left.bind (run row27924Orientation.signs 32 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a1848273b753b253605221303210b39752878175a084857382735073b7535341403121303210b3979173217390738073b75385715471437182713271703192303210)) = box27924_11_gram27_run0 := by decide +kernel

private def box27924_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram27_run0.bind (run row27924Orientation.signs 32 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a184))).map Grid.toRows)
private def box27924_11_gram27_run32 : Option (Grid 12) := box27924_11_gram27_run32Rows.map Grid.ofRows
private theorem box27924_11_gram27_run32_eq : (box27924_11_gram27_run0.bind (run row27924Orientation.signs 32 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a184)) = box27924_11_gram27_run32 := by decide +kernel

private def box27924_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram27_run32.bind (run row27924Orientation.signs 29 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b6))).map Grid.toRows)
private def box27924_11_gram27_run64 : Option (Grid 12) := box27924_11_gram27_run64Rows.map Grid.ofRows
private theorem box27924_11_gram27_run64_eq : (box27924_11_gram27_run32.bind (run row27924Orientation.signs 29 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b6)) = box27924_11_gram27_run64 := by decide +kernel

private theorem box27924_11_gram27_run : box27924_11_gram26_left.bind (run row27924Orientation.signs 93 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a1848273b753b253605221303210b39752878175a084857382735073b7535341403121303210b3979173217390738073b75385715471437182713271703192303210) = box27924_11_gram27_run64 :=
  run_from_eq row27924Orientation.signs 32 61 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a1848273b753b253605221303210b39752878175a084857382735073b7535341403121303210b3979173217390738073b75385715471437182713271703192303210 box27924_11_gram27_run0_eq (run_from_eq row27924Orientation.signs 32 29 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a184 box27924_11_gram27_run32_eq (box27924_11_gram27_run64_eq))

def box27924_11_gram27 : Tree 12 := .close 93 0x21a992a6a265a584a17465b3a7939652a35263529650a540a2b665b39273b253ba43a562a062a35263526052a281502121303210b3975287a2b665b38273b753b253ba43a352635221303210b3975287a2b6b475a57465b38273b753b253ba4365b26352a791b451a541213063203210b3975287b475b175a1848273b753b253605221303210b39752878175a084857382735073b7535341403121303210b3979173217390738073b75385715471437182713271703192303210
private theorem box27924_11_gram27_checked : box27924_11_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram27_run (by decide +kernel)

private def box27924_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram26_right.bind (run row27924Orientation.signs 32 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574a174b753a791b3975287a784a584a184a084a5748573927382732173b753a79184715341327092303210a1849173817321739073807385715471437170313210))).map Grid.toRows)
private def box27924_11_gram28_run0 : Option (Grid 12) := box27924_11_gram28_run0Rows.map Grid.ofRows
private theorem box27924_11_gram28_run0_eq : (box27924_11_gram26_right.bind (run row27924Orientation.signs 32 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574a174b753a791b3975287a784a584a184a084a5748573927382732173b753a79184715341327092303210a1849173817321739073807385715471437170313210)) = box27924_11_gram28_run0 := by decide +kernel

private def box27924_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram28_run0.bind (run row27924Orientation.signs 32 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574))).map Grid.toRows)
private def box27924_11_gram28_run32 : Option (Grid 12) := box27924_11_gram28_run32Rows.map Grid.ofRows
private theorem box27924_11_gram28_run32_eq : (box27924_11_gram28_run0.bind (run row27924Orientation.signs 32 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574)) = box27924_11_gram28_run32 := by decide +kernel

private def box27924_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram28_run32.bind (run row27924Orientation.signs 26 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53))).map Grid.toRows)
private def box27924_11_gram28_run64 : Option (Grid 12) := box27924_11_gram28_run64Rows.map Grid.ofRows
private theorem box27924_11_gram28_run64_eq : (box27924_11_gram28_run32.bind (run row27924Orientation.signs 26 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53)) = box27924_11_gram28_run64 := by decide +kernel

private theorem box27924_11_gram28_run : box27924_11_gram26_right.bind (run row27924Orientation.signs 90 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574a174b753a791b3975287a784a584a184a084a5748573927382732173b753a79184715341327092303210a1849173817321739073807385715471437170313210) = box27924_11_gram28_run64 :=
  run_from_eq row27924Orientation.signs 32 58 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574a174b753a791b3975287a784a584a184a084a5748573927382732173b753a79184715341327092303210a1849173817321739073807385715471437170313210 box27924_11_gram28_run0_eq (run_from_eq row27924Orientation.signs 32 26 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574 box27924_11_gram28_run32_eq (box27924_11_gram28_run64_eq))

def box27924_11_gram28 : Tree 12 := .close 90 0x92a1a29191a0a190921021a9a2b6ba84a174a793b873b273b753a072a352a281b451b397a2b6b475b175ba84a574b873b273ba53b753a352a791b451b397a2b6b475b175a574a174b273ba53b753a352a791b397a2b6a174ba53b753a352a791b397a2b6a574a174b273ba53b753a791b397a574a174b753a791b3975287a784a584a184a084a5748573927382732173b753a79184715341327092303210a1849173817321739073807385715471437170313210
private theorem box27924_11_gram28_checked : box27924_11_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram28_run (by decide +kernel)

def box27924_11_gram26 : Tree 12 := .split 16 0x8597957321735341a04140313210217390734371b89743759175978353717031 1 7 (-102112764181131) box27924_11_gram27 box27924_11_gram28
private theorem box27924_11_gram26_checked : box27924_11_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram26_run box27924_11_gram26_left_eq box27924_11_gram26_right_eq box27924_11_gram27_checked box27924_11_gram28_checked

def box27924_11_gram18 : Tree 12 := .split 2 0x54718271 3 7 (44307553341106) box27924_11_gram19 box27924_11_gram26
theorem box27924_11_gram18_checked : box27924_11_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram18_run box27924_11_gram18_left_eq box27924_11_gram18_right_eq box27924_11_gram19_checked box27924_11_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
