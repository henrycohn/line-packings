module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0303

private def images : List Nat := [
  0x11006441d55cd80208c882aaf931b57c5029808a3caad7a05101147049af40a20228e02090ca2a277c80030993245ea4008232a8c8a66e6d1f140a60228f5935e81440451c006bd028808a390024328a89df20104654a8f4c580100c8941a55b8046484643a905008a908c8651d0121f52014664a33510148bd233b44885480519927808a9205033aad04944abe271a59201142321947400e30a938aca9601c61526c59531030c2a4e2b2a5e62004c5468f4cdc6854022224a64804508c8655d092a91230097185133aa0111125324a202b17a4676c9440522f48ced0008c1190b9ba00510128bd233b6424400623a8c554ce9880822a0d11006532938bd060090c23953ac0c012184a2a33708066209054aae93080ac5e919d40610128bd233a846011ccacd2b818024308e546759c523a31c4019661009043a4d5d60675440411526a804608c8756120008a1190c9ba02200c85424f6d4403310472a159b0045184e442b3942af43445598023008e64e295d4c012184a29f1988066209053eb303d44a46671a58271810a2e692b4c4009cc9aa29a888033915541b37808a40a46855af12244028cca444a448043328e80910a80865498e141120188ea314c710149c5233a84e84c062328a429840527148cef9091020146651e6742a20208a93404548c2621d489a0ea80444494c0308a1190eac24030904629d38d153a448c025c6148045205033aad509122018675226009107548c9ac024408051992788803411553db3008cc51248855e61008e8550d5cc460120e9b12bab274891c04acc2118044424e5b6a2200c8549917d5402310291a15780045205033a6d010465220e9b6a24101253e913b40201904829ed9a040238d364575138064120a936a29100853e913b4d50098472a299cc755c5c93008c148c083915595a0908c4429d56c0552010a7ca2769a001309554d2e120c0941b5595f071a40111145324d34040411547a4755ce0e3008c74cd000888a298a90082321d56c004309d0ab5699b2602184e44175a2a5143c456981492a246012e30848019449322facdd55c1a62a04034002611ca9a6aca0086139105ce0eaae4d315020008613a0caad33848ce10104551a01308ea1a695c00411948941afa99c013093545350098433a134aeb2a41e8688ab302b09bd0d1156600086131d3aad312028a646671a5c4049557c4e34b18e010c28224ba808812a4fab4f1,
  0x104674d0dac140218548b12f928482028f51db281002432869add031002545899d1c0119c8912b15304401952436b0709c6055702b648110065510f6ca0610090ab9699b00e230d21562851840222506aeae300487560b2b64230090aa1af928002304853cf198880322506aeae008ce229914cea62004c9b92bac0c2011d362d31a0080132664add0118047550b6c242200c8839ab9d04a010d0435f2a2212aa9e26100601840436055cdc01180e5c0ad9214220191a1df240900219d05b6b2010c2646897c940208c8929f1a3000010d0135e8500823220a6be540110293d478d180100c4521ed94080120ce62e349008613a6c4c68a011cc348558a14893eaa8898401a919a4806094f3d10f92a22610060088a74cd56c10c74e8450228119d06508a04d023398021a5058d350388c120d45ca0060086839634cdd3aa480609513800232a448a58e0008c120d25c1c0031c450228118ce1020ba1533600861322a4be921208053e476d61583e4d599240084051112336b070046041a82be4a00888650d35ba003004c9b9255c1422028f41db280044029e83b650120048554d3be460088eac16d92006139932468a40806222506aeae10086551914cdce230104d0679a8402191253e3461802242a86be4a011cc120d45ca002300a8cce34b8403121572d3360804342a86be4a651d322811408c20188e9d1698b00e8104833574939840413419e6a7526920182544e06100e4c8678a804509d3624f1a100c7090a89e750104664d517d1002094e99aad82000201c960cf15018e991408a04601882855cb4cd80208ce9b131a280221a15435f2551127aa226100623a00555871a6403088eac16d92002312554357070804442a65cdcc10106231517d24c2380a9d4e34c002311128357570048219d05b6b2008c45510f6ca002184c9b92bac28c74c8a04502331d0a91409a046008c4646895cdc60088eaa16d84846039122562a6080623a6c5a63450082a45874cdc220148919b5838023119372575800462522c4ae6e11008854cb9b980208caa21ed940002015161c6970082432869add0008864414d7ca802094c99935740023111073573a0804419cc5c692201cc120d45ca003088eaa16d8480411991525f49118e02a7538d30010465498f4c6802184a922ad8390201215534ef90000021a251006038c264c91a2902019c8941a55d64dabd028808a388c023a68ab60a,
  0x861215093ead]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (64, 0xe4cf5c282d520c543682f3d6b014a5b82f2e2f088e7fc112d58008c91c3753d2099adf4112d540a0b554266b5a07cc914282d5906df9d83553510c94f1c2d397a07cc910282d5a0c544f42f4a980b4e55c2239ac044b55c0232460a93520265149044b54c282d5609944b8253c93088e8b0112d70008ce88184c3a085f690112d6e070ac80217da307cc9741c2b2206df9481841b0058fc641536d304c6a2c0a349e044b5c80f32cb020b3bc0c34d2028d2f4082d0a01436940232520090b60071c7b01436740233a6004cba40132ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (12, 0x1182c78460b1d1182d404414bc11052e44414bb10ca8a8282d5b10520d43f248e0f4293c3a12f7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (6, 0x13c29f84c15b600455240115a112800e8490cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (47, 0x6643cb1a44350661d671d843507841561e105387860e11990db86911f31a441bc661cf71d843687612191d12d08720b3818802886b41561ad0538713e7d1bcb04c6b416e1b0b04c6b41301ad05206b41421ad04a86b41341a44360531d19198731c5f0b381952d085100a21880268600f4217c2c945c3e8016523905948e616523945b0dba16523b0573f4214d0c74543f6514d0c50510089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (28, 0x1d847cc6b60e114d0db86912191a44368531cf71d841bc7841301e104a8661d191d843607841421e1052078413414c731c7c48e420cfd94810f421990c74713e801f8fd087c48e51f12398720b251f123b07a0dba1990c50620089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (61, 0x84149f21056285336f121c51d88713dd14c644087156c210504c87151e198dbd88713db198645c8413db210547484149c14cdb7887147221c4f585318f821050406636d519863ac8413d821051cc84149b198db346618e121050386636de19863e08413d621051c86636ca19863708714a221c528087149c21c505c87141421c50406636f121c527c871413198644087158a2104f7484151e21055b084147621052888414a014cdb545336cd21c526c87147321c4f605318eb21c50385318e1210505c841414)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (28, 0x23c4e008414a423c4de48b365021c52048713ec14c63bc87157821050708f136a1d8403c7611f622cc1588b40c31a448c869110914c74887610752346b1c8b40c521c52e08714b51a449448715bc1a444288b2d82150e898880a7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (47, 0xba1af8260b090b839412d87288b53358260b020a63553298d548a635512ccab1c982c01298d53ca63550298d670810ec4298d6c0ae25c22c03bdcae25c4298d6bcae25c32b00910ac02462ac571c982c2d288e710a92c11260b048a63512298d444a42f4b260afcc786173288f9c4a239d42846dc09f00402703e1c9a0a6724ca074982c1c260afb89634c12543edc950b9824ca084900ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (81, 0xba1af93242d809829d1314e5c4c527c33149f149829d7260e7dcba1abe260a754c5396d260a700784226260e7a8a11b4d2846bb09829bc32cf214c539703149f089829c71e109889839ed2846cdc9829c531cf210c527c73149f109829cf32d28489839f23242f20a11b422e86afcba1abd260a7609829cc31cf20cc5396f314e5b0a6183029860b4a6182f29860b8a6182c29860aca6182829860a4a6182a30834b8c00d7030035bcc20d3030834bcc00d711e070f0c00df11e070c8781c5030037c8a6185c2043ad8a6186e2b85afcb0099d2b85b04a6186d2b85b00ac01002985f98a617e32985f94a617e430834cc781c6e30037dc781c5c2fc03f49a08e11e071f8bc0077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (18, 0x314e5c8c527c835c350cd70d493149f18ba1ac03542bfc9829dc314e5b8d20c9f3483284ce0afd34034e8cd28ff3382c2ccd29002346b209c0b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (35, 0xe10aca2b85af4ae16be30833ccc20cfb30833e8c20d7b30835f8e10b6f3842ab0c20d8b3083660e10ad538c69c4ae25c13842e18de12eb36426d0d9099036426e8d909963784b80dc0fea36426acd909833683cf4da0e593643cb0d90eaf368384cd90f6a3683b80da0f5f3643e10d90e70)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 3, 2, 1, 0, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 1, 0, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (21, 0x10223d74186da1041b264088f89010b833f82e70fd0b913b08f8cec23d83e894fcf823e13d80860f4154b3c805a8f112683b8950cec23e43aa44dce815a339c2e70e40162)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (4, 0x43c2e390c0b8f42c4d2509910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (22, 0x4d4a325331ace4c02e752f66d44b19b592b126a4a42e812615b8490b42d2132f049049a923918248456891f2883474c1ad1a286c460bb8916685e4461619155966449659911685e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x1370b8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (55, 0x1412f33615041d821b65601805980402d5fe1ea57c84fe5ed00f97b601f5e61e9d7685885d418d57212765c449116e23d85b88f8d6c0b915a9e8915e410759e2b9168672f59e2b8d6405db5899b4d3d6018585a18d16686457982955d65a756a46113a23d7560086156601f44616215487a754cb37d11685c5462b954f7a245358295116864528a2894833005192e9d456859508bf65412f9f459a1811185874fa106d3d841b445a1813a23e24e88f91382543)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (12, 0x6686b399828c9658cbc1948a4f6499b519104d163c55298d0160628c1ad88030561cbb890f286c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (27, 0x1b83fe36686b3d962f316d62b8db7672f6d62b91b58ae26ce04fdb18ae168e2b95a6685c69018d1af65a66b08f85aa253f6a1a18da6685969018dcf1402d3c58058f42f3368e2b85a104ca67818d4f42f9f3c4bf659c9137)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (23, 0x1b83a3d6e0b37dbf330074d9b4dd1813f7381329c9154b73405a9ca65a77299699b81b616e04911c915a37182e0dc5127670e4611c10b9d658568996154a6fc56e1bc01606602f01ba1349)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (28, 0x7e4bcc5f728a27c46d95f51acf7c82e81dd402f7c46da1ee60187b900bdec403e7ae13f9e887a9794ff8de53a3d4106ca5e74ba778c18dde51b6178c18d1e0126877c6c99dd2d0b774e909041b2c768a20dd9030575c2f01d40b8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (3, 0x1ff0b827f02e09fa134b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0x2000b91)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0303
