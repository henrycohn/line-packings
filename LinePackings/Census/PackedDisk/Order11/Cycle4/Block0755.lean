module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0755

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30200 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 5, 2, 0, 2, 0, 5, 2, 1] 7 95 w = true :=
  ⟨unpackHints 4 16 72 [
      (96, 0x12215200d373140d7701154408d363a1103301194408d35ba1171e01194408d35ba1261d12215200d373140fc501152408d463a10f2b01152408d463a10eae12215200d373140e4cab8804c6666ac668b0ab8804c6666ac668b2ab8804c6666ac668b1ab8804c6666ac668b4ab8804c6666ac668b31225530091531d65b7011949284e322157d4ab8804c6666ac668c500912819ca232b2508928807d202434f2160928807d202434f2161928807d202434f215f928807d602434f214e928807d602434f214d928807d602434f214f71a151009362904f249a4807c682534f54879a4807c682534f54868a4807d642534f54648a4807d642534f54638a4807d642534f546533ab31009162902d05a30804c66672c657f7a30804c66672c657f600955819c9232556e5a30804c66672c657cfa30804c66672c657cea30804c66672c657cda30804c66672c657f9a30804c66672c657f8a30804c66672c657d1a30804c66672c657d0a30804c66672c6589aa30804c66672c65899a30804c66672c65898a30804c66672c6589ca30804c66672c6589b8b0804cea672c658c6a30804c66672c6589da30804c66672c6589e8b0804cea672c658c740804951ea89da341f011949284e322158ab011949284e322158a3a30804c66672c659a21008a71a12436a3e65a30804c66672c659aa20048a31f251e3269d928807d202434f27bf928807d202434f27c0928807d202434f27be928807d602434f27a7928807d602434f27a6928807d602434f27a8928807d202434f27c1928807d602434f27ac928807d602434f27ad928807d602434f27ae011d46285032256f85a30804c64253cf815a732755101030914fdb12a75200cd441c718d652335100e309131c3652335100e309131c82004a719914ceb54ad011949284e322157fba30804c64253cf81571008a619d2442a205a928807d602434f1fa0928807d602434f1f9f928807d602434f1fa1928807d602434f1f9e551028c980238e5425928806520243cf4813928806520243cf48141008a619d2442a21e1928806520243cf4817928806520243cf4818928806520243cf4816928806520243cf4811652335100e309131ec928807d202434f1fdd928807d202434f1fde928807d202434f1fdc928807d602434f1fd0928807d602434f1fcf928807d602434f1fd1200487199255232bbb),
      (19, 0x1154408d363a1102901194408d35ba1171901194408d35ba1261801152408d463a10ea412215200d373140e4b12215200d373140e9012255200cb8398433712255200cb83981cb801194408d35ba1171301194408d35ba1260c12215200d373140e4a12215200d37314112712255200cb839843b612255200cb83981d4a40804ac9ea89da2dd901154408d363a1106c01194408d372e117f040804ac9ea89da317401152408d463a10ecb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30201 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 2, 0, 2, 0, 5, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30202 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 0, 5, 2, 1] 8 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x88a543008e42990b7688a543008e42990a7a88a543008e42990b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30203 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30204 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30205 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30206 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30207 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30208 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30209 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] 5 27 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30210 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 2, 0, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30211 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30212 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 1, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30213 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30214 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 2, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30215 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 2, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30216 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30217 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30218 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 1, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30219 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 2, 0, 5, 2, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30220 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30221 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30222 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30223 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 1, 2, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30224 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 1, 2, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30225 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30226 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30227 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30228 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 1, 2, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30229 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30230 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 2, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30231 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30232 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 1, 2, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30233 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30234 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 2, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30235 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 1, 2, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30236 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 0, 1, 2, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30237 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 1, 2, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30238 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 2, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30239 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 2, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0755
