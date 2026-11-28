module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0800

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 1, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 4, 5, 2, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 1, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 1, 0, 0, 4, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x4e91229e919da0fed04dd511a092adb12dca426e1a58601153a86000827a906849b00f6008c48b148951f0be6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (9, 0x3080e51190acd228f41180e51113ac1b0b460100c408d19b9702c1100c8aba0a934a1a9c0104c9214ea44e32c60104a71992ac532cb30104c9214ea44e15850104a71992ac53121b0022e1a58601159158)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0xe1a5860115910e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (44, 0x104e42990acce502d951ea3c58201127dc0951ea3c58201127daa2014e408d3ac1b4d4c2014c408d19bab2cf52014e408d3ac1b45030104c42a8e9c4e320e951ea3c58201127dbe008865220e9d5b2eda0104c42a8e9c4e321b0104a339919d534fdf2014c408d19bab12510104a3328f8cd331c20104a3328f8cd331c701186a2850921f61993008e50913ac1b592100948200cf6c26073a0008c408d19b9700b03004e51190acd25975955ea3c58201127db8100c861150ac9f285210088619d0acd6283f0080822a4d7c4f06fe049ea3c582011207a50004c4114e9c4e00e4011c662852a2237857a45ea3cd8201127e5840a4a3008f8b2b46f0a45ea3cd8201127e5a5080c3228e9c4a7c6e2018a309117caa32d301844441cc9d57711101a044094c9d1e71a80090a3008f8b27066d0104c42a8e9c4e14bb0104c42a8e9c4e14cc20182ab8c8941663db010cc409538d1e5b01201ca81854921a5c882014e408d3ac1b63ea0104c419d19d575ad80004a3008f8b1391650000a3090c8bca91910104a3328f8cd3148a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 5 30 w = true :=
  ⟨unpackHints 4 16 72 [
      (37, 0x510123090f6c2a10ff30044441cc9d574b640184c411517caa0b370100a3090f6c2600a13004e44a0caacb4ed115148200cf6c2670b6a49ea3c58201127dd1118122290d7d2377b60288c408d19bab11d53081223a0d5d524c8c3081023a8d5cd24b3ea49ea3c58201127dd01180822a4d7d6370f40184c411538d1e11c701854411517c9a0b50118102224b6d5f1ab83081023a8d5cd24b3f1100a322517d5a65ef100ca8490ca3ca76a0008ca83892a3134a4151014309117c9a4523a49ea3c58201127dd251014309117c9a6427a49ea3c58201127dce0114e408d3ac1b63e2008c48398aa4d31d3351014309117c9a6397100ca8224ca3ca715551014309117c9a638c0100a309117c9a047e100905224eab4f15760100a309117c9a0647100c87424aa34a1b782014c408d19bab2c9a2014c408d19bab1207010464298e9d2214ac000483008d7aa39120)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (10, 0xa3013119c92ae1104503013119c92ae100ac2014f122476d6014ac010505224d3be92c9a010505224d3be912070000c119c92ae191202014f122476d601596aba636452751001fa8010555220d3be50f5400011119892add911b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 0, 2, 0, 2, 1, 0, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x40a4f011478d1915a840a4f011478d19154f2014f122476d6015b0aba636452751001fab01151119899d1d0bb401193119c95d611b7a01193119c95d61126b9baa36452751001fafa3a636452751001faa201503090d9ba80b91201503090d9ba80b899d22363d2751001f259d22363d2751001f26000903090d5ba400398d66363d2751001f31ace2363d2751001f2404e2363d2751000187010526290f3c691509201523090f6c2812039d22363d2751001f280004e200cb4b20911d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0800
