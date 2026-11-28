module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1485_right.bind (run row17503Orientation.signs 6 0x95a1a94191a891a451a487a1))).map Grid.toRows)
private def box17503_12_gram1505_run0 : Option (Grid 11) := box17503_12_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1505_run0_eq : (box17503_12_gram1485_right.bind (run row17503Orientation.signs 6 0x95a1a94191a891a451a487a1)) = box17503_12_gram1505_run0 := by decide +kernel

private theorem box17503_12_gram1505_run : box17503_12_gram1485_right.bind (run row17503Orientation.signs 6 0x95a1a94191a891a451a487a1) = box17503_12_gram1505_run0 :=
  box17503_12_gram1505_run0_eq

private def box17503_12_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1505_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1505_left : Option (Grid 11) := box17503_12_gram1505_leftRows.map Grid.ofRows
private theorem box17503_12_gram1505_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1505_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1505_left := by decide +kernel

private def box17503_12_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1505_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1505_right : Option (Grid 11) := box17503_12_gram1505_rightRows.map Grid.ofRows
private theorem box17503_12_gram1505_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1505_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1505_right := by decide +kernel

private def box17503_12_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1505_left.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a886a7708387a184a170a150a140a1a081))).map Grid.toRows)
private def box17503_12_gram1506_run0 : Option (Grid 11) := box17503_12_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1506_run0_eq : (box17503_12_gram1505_left.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a886a7708387a184a170a150a140a1a081)) = box17503_12_gram1506_run0 := by decide +kernel

private def box17503_12_gram1506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1506_run0.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a8))).map Grid.toRows)
private def box17503_12_gram1506_run8 : Option (Grid 11) := box17503_12_gram1506_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1506_run8_eq : (box17503_12_gram1506_run0.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a8)) = box17503_12_gram1506_run8 := by decide +kernel

private def box17503_12_gram1506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1506_run8.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381))).map Grid.toRows)
private def box17503_12_gram1506_run16 : Option (Grid 11) := box17503_12_gram1506_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1506_run16_eq : (box17503_12_gram1506_run8.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381)) = box17503_12_gram1506_run16 := by decide +kernel

private def box17503_12_gram1506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1506_run16.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a8659851988295619460849031))).map Grid.toRows)
private def box17503_12_gram1506_run24 : Option (Grid 11) := box17503_12_gram1506_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1506_run24_eq : (box17503_12_gram1506_run16.bind (run row17503Orientation.signs 8 0x9062605292a16071a25150315021213032a8659851988295619460849031)) = box17503_12_gram1506_run24 := by decide +kernel

private def box17503_12_gram1506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1506_run24.bind (run row17503Orientation.signs 7 0x9062605292a16071a25150315021))).map Grid.toRows)
private def box17503_12_gram1506_run32 : Option (Grid 11) := box17503_12_gram1506_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1506_run32_eq : (box17503_12_gram1506_run24.bind (run row17503Orientation.signs 7 0x9062605292a16071a25150315021)) = box17503_12_gram1506_run32 := by decide +kernel

private theorem box17503_12_gram1506_run : box17503_12_gram1505_left.bind (run row17503Orientation.signs 39 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a886a7708387a184a170a150a140a1a081) = box17503_12_gram1506_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a886a7708387a184a170a150a140a1a081 box17503_12_gram1506_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a8 box17503_12_gram1506_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381 box17503_12_gram1506_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9062605292a16071a25150315021213032a8659851988295619460849031 box17503_12_gram1506_run24_eq (box17503_12_gram1506_run32_eq))))

def box17503_12_gram1506 : Tree 11 := .close 39 0x9062605292a16071a25150315021213032a865985198829561946084903186a964a995a853a8a69792a397a19381a251a9412150a31091a861a851a850a886a7708387a184a170a150a140a1a081
private theorem box17503_12_gram1506_checked : box17503_12_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1505_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1506_run (by decide +kernel)

private def box17503_12_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1505_right.bind (run row17503Orientation.signs 8 0x659864a997a895a8a251a941903191a851a886a7))).map Grid.toRows)
private def box17503_12_gram1507_run0 : Option (Grid 11) := box17503_12_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1507_run0_eq : (box17503_12_gram1505_right.bind (run row17503Orientation.signs 8 0x659864a997a895a8a251a941903191a851a886a7)) = box17503_12_gram1507_run0 := by decide +kernel

private def box17503_12_gram1507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1507_run0.bind (run row17503Orientation.signs 2 0x659864a9))).map Grid.toRows)
private def box17503_12_gram1507_run8 : Option (Grid 11) := box17503_12_gram1507_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1507_run8_eq : (box17503_12_gram1507_run0.bind (run row17503Orientation.signs 2 0x659864a9)) = box17503_12_gram1507_run8 := by decide +kernel

private theorem box17503_12_gram1507_run : box17503_12_gram1505_right.bind (run row17503Orientation.signs 10 0x659864a997a895a8a251a941903191a851a886a7) = box17503_12_gram1507_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x659864a997a895a8a251a941903191a851a886a7 box17503_12_gram1507_run0_eq (box17503_12_gram1507_run8_eq)

private def box17503_12_gram1507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1507_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1507_left : Option (Grid 11) := box17503_12_gram1507_leftRows.map Grid.ofRows
private theorem box17503_12_gram1507_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1507_run8 0 0 1 8 (187740317091245) false = box17503_12_gram1507_left := by decide +kernel

private def box17503_12_gram1507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1507_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1507_right : Option (Grid 11) := box17503_12_gram1507_rightRows.map Grid.ofRows
private theorem box17503_12_gram1507_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1507_run8 0 0 1 8 (187740317091245) true = box17503_12_gram1507_right := by decide +kernel

private def box17503_12_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1507_left.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a1503153a851987183a3819381a08190818031))).map Grid.toRows)
private def box17503_12_gram1508_run0 : Option (Grid 11) := box17503_12_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1508_run0_eq : (box17503_12_gram1507_left.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a1503153a851987183a3819381a08190818031)) = box17503_12_gram1508_run0 := by decide +kernel

private def box17503_12_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1508_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a15031))).map Grid.toRows)
private def box17503_12_gram1508_run8 : Option (Grid 11) := box17503_12_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1508_run8_eq : (box17503_12_gram1508_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a15031)) = box17503_12_gram1508_run8 := by decide +kernel

private def box17503_12_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1508_run8.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a285829592a1a285829592a1a2853210))).map Grid.toRows)
private def box17503_12_gram1508_run16 : Option (Grid 11) := box17503_12_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1508_run16_eq : (box17503_12_gram1508_run8.bind (run row17503Orientation.signs 8 0xa285829592a1a285829592a1a285829592a1a285829592a1a2853210)) = box17503_12_gram1508_run16 := by decide +kernel

private def box17503_12_gram1508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1508_run16.bind (run row17503Orientation.signs 6 0xa285829592a1a285829592a1))).map Grid.toRows)
private def box17503_12_gram1508_run24 : Option (Grid 11) := box17503_12_gram1508_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1508_run24_eq : (box17503_12_gram1508_run16.bind (run row17503Orientation.signs 6 0xa285829592a1a285829592a1)) = box17503_12_gram1508_run24 := by decide +kernel

private theorem box17503_12_gram1508_run : box17503_12_gram1507_left.bind (run row17503Orientation.signs 30 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a1503153a851987183a3819381a08190818031) = box17503_12_gram1508_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a1503153a851987183a3819381a08190818031 box17503_12_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a15031 box17503_12_gram1508_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa285829592a1a285829592a1a285829592a1a285829592a1a2853210 box17503_12_gram1508_run16_eq (box17503_12_gram1508_run24_eq)))

private def box17503_12_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1508_run24 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1508_left : Option (Grid 11) := box17503_12_gram1508_leftRows.map Grid.ofRows
private theorem box17503_12_gram1508_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1508_run24 0 0 1 10 (143883837093418) false = box17503_12_gram1508_left := by decide +kernel

private def box17503_12_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1508_run24 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1508_right : Option (Grid 11) := box17503_12_gram1508_rightRows.map Grid.ofRows
private theorem box17503_12_gram1508_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1508_run24 0 0 1 10 (143883837093418) true = box17503_12_gram1508_right := by decide +kernel

private def box17503_12_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1508_left.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a842968295504384a154a192a140a1a381a251a941a031))).map Grid.toRows)
private def box17503_12_gram1509_run0 : Option (Grid 11) := box17503_12_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run0_eq : (box17503_12_gram1508_left.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a842968295504384a154a192a140a1a381a251a941a031)) = box17503_12_gram1509_run0 := by decide +kernel

private def box17503_12_gram1509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a8429682955043))).map Grid.toRows)
private def box17503_12_gram1509_run8 : Option (Grid 11) := box17503_12_gram1509_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run8_eq : (box17503_12_gram1509_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a8429682955043)) = box17503_12_gram1509_run8 := by decide +kernel

private def box17503_12_gram1509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a251425150312150))).map Grid.toRows)
private def box17503_12_gram1509_run16 : Option (Grid 11) := box17503_12_gram1509_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run16_eq : (box17503_12_gram1509_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a251425150312150)) = box17503_12_gram1509_run16 := by decide +kernel

private def box17503_12_gram1509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a28561949243))).map Grid.toRows)
private def box17503_12_gram1509_run24 : Option (Grid 11) := box17503_12_gram1509_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run24_eq : (box17503_12_gram1509_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a28561949243)) = box17503_12_gram1509_run24 := by decide +kernel

private def box17503_12_gram1509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130))).map Grid.toRows)
private def box17503_12_gram1509_run32 : Option (Grid 11) := box17503_12_gram1509_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run32_eq : (box17503_12_gram1509_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130)) = box17503_12_gram1509_run32 := by decide +kernel

private def box17503_12_gram1509_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a582956194))).map Grid.toRows)
private def box17503_12_gram1509_run40 : Option (Grid 11) := box17503_12_gram1509_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run40_eq : (box17503_12_gram1509_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a582956194)) = box17503_12_gram1509_run40 := by decide +kernel

private def box17503_12_gram1509_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run40.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a9416521502191802130))).map Grid.toRows)
private def box17503_12_gram1509_run48 : Option (Grid 11) := box17503_12_gram1509_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run48_eq : (box17503_12_gram1509_run40.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251a9416521502191802130)) = box17503_12_gram1509_run48 := by decide +kernel

private def box17503_12_gram1509_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run48.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a2717261))).map Grid.toRows)
private def box17503_12_gram1509_run56 : Option (Grid 11) := box17503_12_gram1509_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run56_eq : (box17503_12_gram1509_run48.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a2717261)) = box17503_12_gram1509_run56 := by decide +kernel

private def box17503_12_gram1509_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1509_run56.bind (run row17503Orientation.signs 2 0x60737092))).map Grid.toRows)
private def box17503_12_gram1509_run64 : Option (Grid 11) := box17503_12_gram1509_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1509_run64_eq : (box17503_12_gram1509_run56.bind (run row17503Orientation.signs 2 0x60737092)) = box17503_12_gram1509_run64 := by decide +kernel

private theorem box17503_12_gram1509_run : box17503_12_gram1508_left.bind (run row17503Orientation.signs 66 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a842968295504384a154a192a140a1a381a251a941a031) = box17503_12_gram1509_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a842968295504384a154a192a140a1a381a251a941a031 box17503_12_gram1509_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a8429682955043 box17503_12_gram1509_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a251425150312150 box17503_12_gram1509_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a28561949243 box17503_12_gram1509_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130 box17503_12_gram1509_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a582956194 box17503_12_gram1509_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x60737092609297629052605292a19081a27172616351a2517251a9416521502191802130 box17503_12_gram1509_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x60737092609297629052605292a19081a2717261 box17503_12_gram1509_run56_eq (box17503_12_gram1509_run64_eq))))))))

def box17503_12_gram1509 : Tree 11 := .close 66 0x60737092609297629052605292a19081a27172616351a2517251a94165215021918021306120321032a86598509882a5829561949052605292a18671a251502164802130321032a8659882a58295a285619492435043605275a14351a25142515031215064a995a893a853a851a842968295504384a154a192a140a1a381a251a941a031
private theorem box17503_12_gram1509_checked : box17503_12_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1508_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1509_run (by decide +kernel)

private def box17503_12_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1508_right.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a387a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram1510_run0 : Option (Grid 11) := box17503_12_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1510_run0_eq : (box17503_12_gram1508_right.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a387a184a154a140a1a381a081a941a031)) = box17503_12_gram1510_run0 := by decide +kernel

private def box17503_12_gram1510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1510_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a3))).map Grid.toRows)
private def box17503_12_gram1510_run8 : Option (Grid 11) := box17503_12_gram1510_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1510_run8_eq : (box17503_12_gram1510_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a3)) = box17503_12_gram1510_run8 := by decide +kernel

private def box17503_12_gram1510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1510_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a8))).map Grid.toRows)
private def box17503_12_gram1510_run16 : Option (Grid 11) := box17503_12_gram1510_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1510_run16_eq : (box17503_12_gram1510_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a8)) = box17503_12_gram1510_run16 := by decide +kernel

private def box17503_12_gram1510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1510_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a35043))).map Grid.toRows)
private def box17503_12_gram1510_run24 : Option (Grid 11) := box17503_12_gram1510_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1510_run24_eq : (box17503_12_gram1510_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a35043)) = box17503_12_gram1510_run24 := by decide +kernel

private def box17503_12_gram1510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1510_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a241))).map Grid.toRows)
private def box17503_12_gram1510_run32 : Option (Grid 11) := box17503_12_gram1510_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1510_run32_eq : (box17503_12_gram1510_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a19081a2514251a241)) = box17503_12_gram1510_run32 := by decide +kernel

private theorem box17503_12_gram1510_run : box17503_12_gram1508_right.bind (run row17503Orientation.signs 40 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a387a184a154a140a1a381a081a941a031) = box17503_12_gram1510_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a387a184a154a140a1a381a081a941a031 box17503_12_gram1510_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a3 box17503_12_gram1510_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a8 box17503_12_gram1510_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a35043 box17503_12_gram1510_run24_eq (box17503_12_gram1510_run32_eq))))

def box17503_12_gram1510 : Tree 11 := .close 40 0x9052504254a192a19081a2514251a2412130321032a8429682a5829592a350434351a2516480213095a893a853a832a891a851a886a7a697829591a451a492a387a184a154a140a1a381a081a941a031
private theorem box17503_12_gram1510_checked : box17503_12_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1508_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1510_run (by decide +kernel)

def box17503_12_gram1508 : Tree 11 := .split 30 0xa285829592a1a285829592a1a285829592a1a285829592a1a28532108295605292a14351a251215054a1503153a851987183a3819381a08190818031 1 10 (143883837093418) box17503_12_gram1509 box17503_12_gram1510
private theorem box17503_12_gram1508_checked : box17503_12_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1507_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1508_run box17503_12_gram1508_left_eq box17503_12_gram1508_right_eq box17503_12_gram1509_checked box17503_12_gram1510_checked

private def box17503_12_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1507_right.bind (run row17503Orientation.signs 8 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697605287a184a150a140a1a981a381a081))).map Grid.toRows)
private def box17503_12_gram1511_run0 : Option (Grid 11) := box17503_12_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1511_run0_eq : (box17503_12_gram1507_right.bind (run row17503Orientation.signs 8 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697605287a184a150a140a1a981a381a081)) = box17503_12_gram1511_run0 := by decide +kernel

private def box17503_12_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1511_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697))).map Grid.toRows)
private def box17503_12_gram1511_run8 : Option (Grid 11) := box17503_12_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1511_run8_eq : (box17503_12_gram1511_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697)) = box17503_12_gram1511_run8 := by decide +kernel

private def box17503_12_gram1511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1511_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a2412130321032a8429682a592a39381a251))).map Grid.toRows)
private def box17503_12_gram1511_run16 : Option (Grid 11) := box17503_12_gram1511_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1511_run16_eq : (box17503_12_gram1511_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a2412130321032a8429682a592a39381a251)) = box17503_12_gram1511_run16 := by decide +kernel

private def box17503_12_gram1511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1511_run16.bind (run row17503Orientation.signs 4 0xa291a2519251a241))).map Grid.toRows)
private def box17503_12_gram1511_run24 : Option (Grid 11) := box17503_12_gram1511_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1511_run24_eq : (box17503_12_gram1511_run16.bind (run row17503Orientation.signs 4 0xa291a2519251a241)) = box17503_12_gram1511_run24 := by decide +kernel

private theorem box17503_12_gram1511_run : box17503_12_gram1507_right.bind (run row17503Orientation.signs 28 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697605287a184a150a140a1a981a381a081) = box17503_12_gram1511_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697605287a184a150a140a1a981a381a081 box17503_12_gram1511_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697 box17503_12_gram1511_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a2519251a2412130321032a8429682a592a39381a251 box17503_12_gram1511_run16_eq (box17503_12_gram1511_run24_eq)))

def box17503_12_gram1511 : Tree 11 := .close 28 0xa291a2519251a2412130321032a8429682a592a39381a251a94121a06480a21091a851a886a7a697605287a184a150a140a1a981a381a081
private theorem box17503_12_gram1511_checked : box17503_12_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1507_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1511_run (by decide +kernel)

def box17503_12_gram1507 : Tree 11 := .split 10 0x659864a997a895a8a251a941903191a851a886a7 1 8 (187740317091245) box17503_12_gram1508 box17503_12_gram1511
private theorem box17503_12_gram1507_checked : box17503_12_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1505_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1507_run box17503_12_gram1507_left_eq box17503_12_gram1507_right_eq box17503_12_gram1508_checked box17503_12_gram1511_checked

def box17503_12_gram1505 : Tree 11 := .split 6 0x95a1a94191a891a451a487a1 8 10 (-87961694398549) box17503_12_gram1506 box17503_12_gram1507
theorem box17503_12_gram1505_checked : box17503_12_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1485_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1505_run box17503_12_gram1505_left_eq box17503_12_gram1505_right_eq box17503_12_gram1506_checked box17503_12_gram1507_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
