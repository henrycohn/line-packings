module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case25771 : FaceCase 12 Order12.bounds tab12 where
  index := 25771
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,beg,cfkI,cld,dlKG,eLk,gjLI,hJKi",12,0xa50001840000100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a693c5848,0x6c0c895de58,0x859c64,0x7de274,0xa652485,0x13ab5695,0x468c3,0x560d3,0x56d03,0x5e913,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 10], 2⟩,
    .sector ⟨10, [2, 8, 12], 2⟩,
    .sector ⟨10, [8, 12, 2], 1⟩,
    .sector ⟨16, [6, 22, 21, 13], 3⟩,
    .sector ⟨22, [14, 19, 21, 16], 1⟩,
    .fan ⟨8,10,2,6⟩,
    .fan ⟨22,19,21,16⟩]
  tree := .box (.close 10 0x7164748364736173765387918491978175417531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25777 : FaceCase 12 Order12.bounds tab12 where
  index := 25777
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bejg,cfIk,ckd,dGl,elf,gLh,iKj",12,0x940000140000500204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x751844,0x6d5e54,0x83573bd1c68,0x895a065,0x11bcd275,0x7d6d2532278,0x2a483,0x4d693,0xa5e2c4,0x85aad4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨10, [2, 8, 18, 12], 3⟩,
    .sector ⟨10, [8, 18, 12, 2], 2⟩,
    .sector ⟨16, [6, 13, 22], 1⟩,
    .sector ⟨20, [12, 23, 14], 2⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 5 0x71646173765375417531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25778 : FaceCase 12 Order12.bounds tab12 where
  index := 25778
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bejg,cfjkI,cld,dKG,eLkgf,gjLI,hJK",12,0xa10001840001500204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a693c5848,0x6c0c895de58,0x10ad9c65,0xfbd2275,0x2a483,0x4d693,0x324a3,0x4dab3,0x524c3,0x468c3,0x560d3,0x4ead3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 10], 2⟩,
    .sector ⟨12, [4, 10, 18, 20, 17], 4⟩,
    .sector ⟨22, [14, 19, 21], 1⟩,
    .fan ⟨20,17,12,18⟩]
  tree := .box (.close 2 0x98718720)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25785 : FaceCase 12 Order12.bounds tab12 where
  index := 25785
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bejk,ckI,cld,dlG,eLkf,fjLg,hJKi",12,0xa50001050000500204001400410444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a693c5848,0x6c0c895de58,0x859c64,0x7de274,0x2a483,0x4d693,0x524a3,0x4eab3,0x8de8c4,0xada0d4,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨10, [2, 8, 18, 20], 2⟩,
    .sector ⟨10, [2, 8, 18, 20], 3⟩,
    .sector ⟨10, [8, 18, 20, 2], 2⟩,
    .sector ⟨22, [14, 19, 21, 16], 2⟩]
  tree := .box (.close 2 0xa194a174)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25787 : FaceCase 12 Order12.bounds tab12 where
  index := 25787
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bejk,ckI,cld,dlKG,eLkf,fjIg,hJi",12,0x250001850000500204001400410444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a693c5848,0x6c0c895de58,0x859c64,0x7de274,0x2a483,0x4d693,0x524a3,0x4eab3,0x468c3,0x560d3,0xaced04,0xbca914]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [6, 18, 10, 2], 1⟩,
    .sector ⟨18, [8, 23, 20, 10], 1⟩,
    .sector ⟨18, [23, 20, 10, 8], 2⟩,
    .sector ⟨20, [10, 18, 17, 12], 2⟩,
    .sector ⟨20, [18, 17, 12, 10], 1⟩,
    .fan ⟨8,10,2,6⟩,
    .fan ⟨10,2,8,18⟩]
  tree := .box (.close 6 0xb85485939853849193519841)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25788 : FaceCase 12 Order12.bounds tab12 where
  index := 25788
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bejk,ckI,cld,dlKG,eLkf,fjLIg,hJKi",12,0xa50001850000500204001400410444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a693c5848,0x6c0c895de58,0x859c64,0x7de274,0x2a483,0x4d693,0x524a3,0x4eab3,0x468c3,0x560d3,0x56d03,0x5e913,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [6, 18, 10, 2], 1⟩,
    .sector ⟨20, [10, 18, 23, 17, 12], 3⟩,
    .fan ⟨8,18,10,2⟩,
    .fan ⟨8,10,2,6⟩,
    .fan ⟨22,19,21,16⟩]
  tree := .box (.close 3 0x985385919351)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25807 : FaceCase 12 Order12.bounds tab12 where
  index := 25807
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bek,ckIl,cld,dKGj,eiL,fIg,gJh",12,0x214000850010100204001400410444145,[0x8ca28406,0x338804,0x8c03,0x1c613,0x6bab4a16,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x855699d9c68,0x44a064,0x8cd274,0x7de48552278,0xb4e2c4,0x468c3,0x560d3,0x84aed4]⟩
  orientation := .signed 0x4b8cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004184700000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,15,10,20,0⟩,⟨0,17,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨15,14,7,17,8⟩,⟨15,13,8,18,6⟩,⟨15,19,18,23,7⟩,⟨15,11,23,15,5⟩,⟨15,5,15,7,1⟩,⟨17,16,17,12,19⟩,⟨10,12,22,14,4⟩,⟨14,8,7,9,3⟩,⟨19,18,16,13,18⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨12,9,9,11,3⟩]
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩]
  tree := .box (.close 1 0x7143)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25824 : FaceCase 12 Order12.bounds tab12 where
  index := 25824
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bekg,cfIl,cld,dKG,eLk,fjI,gJh",12,0x214001810000100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x2159d9c66,0x112bb6066,0x22cb4d276,0x1f7952276,0x552484,0x9d5694,0x6468a4,0xac1ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨10, [2, 8, 20, 12], 3⟩,
    .sector ⟨10, [8, 20, 12, 2], 2⟩,
    .sector ⟨16, [6, 21, 13], 2⟩,
    .sector ⟨22, [12, 19, 14], 2⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 5 0x71646173765375417531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25825 : FaceCase 12 Order12.bounds tab12 where
  index := 25825
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bekg,cfk,cld,dKj,eiL,fIlg,hkJ",12,0x610000850010100004001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0xeb51845,0xdadde55,0x855699d9c68,0x44a064,0x8cd274,0x7de48552278,0x328a3,0x55ab3,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨10, [2, 8, 20, 12], 2⟩,
    .sector ⟨10, [8, 20, 12, 2], 1⟩,
    .sector ⟨22, [14, 20, 19], 1⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 5 0xa481a471a75175417531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25829 : FaceCase 12 Order12.bounds tab12 where
  index := 25829
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bekg,cfkl,cld,dKj,eiL,fIg,gJh",12,0x214000850010100004001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x855699d9c68,0x44a064,0x8cd274,0x7de48552278,0x328a3,0x55ab3,0x169c68c5,0x1584aed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨10, [8, 20, 12, 2], 2⟩,
    .sector ⟨12, [10, 20, 22, 4], 2⟩,
    .sector ⟨18, [8, 16, 23], 2⟩,
    .sector ⟨18, [16, 23, 8], 1⟩,
    .sector ⟨20, [10, 17, 12], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 15 0xb573b350b530b085b875b375b065607475647654b3545043754175318540)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25830 : FaceCase 12 Order12.bounds tab12 where
  index := 25830
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bekg,cfkl,cld,dKj,eiL,fIlg,gkJh",12,0x614000850010100004001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x855699d9c68,0x44a064,0x8cd274,0x7de48552278,0x328a3,0x55ab3,0x5a8c3,0x56ed3,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨10, [2, 8, 20, 12], 2⟩,
    .sector ⟨10, [8, 20, 12, 2], 1⟩,
    .sector ⟨22, [20, 19, 14, 12], 2⟩]
  tree := .box (.close 2 0xa481a471)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25838 : FaceCase 12 Order12.bounds tab12 where
  index := 25838
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bekg,cfl,cld,dKj,eiL,fIl,gkJh",12,0x614000810010100004001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x855699d9c68,0x44a064,0x8cd274,0x7de48552278,0x65a8a4,0xaddab4,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨10, [2, 8, 20, 12], 2⟩,
    .sector ⟨10, [8, 20, 12, 2], 1⟩,
    .sector ⟨22, [20, 19, 14, 12], 2⟩]
  tree := .box (.close 2 0xa481a471)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
